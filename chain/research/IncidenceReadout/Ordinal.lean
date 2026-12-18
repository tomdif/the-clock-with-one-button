import Decoding
import IntervalScore

/-! The observer at offset zero needs only a weak ordering, ties included.
An unknown strictly increasing ruler may be used separately at every anchor. -/
open w357961 BranchContact IntegerLine
noncomputable section
namespace Incidence
variable {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)

def raw (a b : ℤ) (k : ℝ) : ℝ := observe D (direction D a) (direction D b) k
def peak (Z : v359527) (p : Nat.Primes) := score Z p coinX coinY coinZ 1 0

theorem attained {a b : ℤ} (h : ¬ p.val ∣ (b-a).natAbs) :
    raw D a b 0 = peak Z p := by
  have nz : (b-a).natAbs ≠ 0 := fun e => h (by rw [e]; exact dvd_zero _)
  rw [raw,coordinateFormula,translation (coins Z) p nz,height_eq,height,
    Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero,sub_zero]
  rfl

theorem lower {a b : ℤ} (ne : a ≠ b) (h : p.val ∣ (b-a).natAbs) :
    raw D a b 0 < peak Z p := by
  have nz : (b-a).natAbs ≠ 0 := by omega
  have bad : 0 ≠ height p (b-a).natAbs := (p.2.factorization_pos_of_dvd nz h).ne
  have ub := miss (coins Z) p nz bad
  rw [Nat.cast_zero] at ub
  rw [raw, coordinateFormula, peak]
  linarith only [ub,center (coins Z) p]

theorem upper {a b : ℤ} (ne : a ≠ b) : raw D a b 0 ≤ peak Z p := by
  by_cases h : p.val ∣ (b-a).natAbs
  · exact (lower D ne h).le
  · exact (attained D h).le

theorem unitStep (a : ℤ) : raw D a (a+1) 0 = peak Z p := by
  apply attained
  rw [show (a+1-a).natAbs = 1 by omega]
  exact p.2.not_dvd_one

/- Relabel all points, preserving no distinguished origin or order. -/
variable {S B I : Type*} [LinearOrder B]

theorem best_iff (e : ℤ ≃ S) (v : S → S → B)
    (f : S → ℝ → B) (hf : ∀ x, StrictMono (f x))
    (hv : ∀ a b : ℤ, a ≠ b → v (e a) (e b) = f (e a) (raw D a b 0))
    (a b : ℤ) :
    best v (e a) (e b) ↔ (a : ZMod p.val) ≠ (b : ZMod p.val) := by
  rw [ne_eq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd]
  constructor
  · rintro ⟨ne,h⟩ d
    have ne' : a ≠ b := fun eq => ne (congrArg e eq)
    have ns : a ≠ a+1 := by omega
    have g := h (e (a+1)) (e.injective.ne ns)
    rw [hv _ _ ns,hv _ _ ne',unitStep] at g
    exact (not_le_of_gt (hf (e a) (lower D ne' d))) g
  · intro d
    have ne : a ≠ b := by
      intro eq
      subst b
      exact d (by simp)
    refine ⟨e.injective.ne ne,?_⟩
    intro z hz
    obtain ⟨c,rfl⟩ := e.surjective z
    have hc : a ≠ c := fun eq => hz (congrArg e eq)
    rw [hv _ _ hc,hv _ _ ne,attained D d]
    exact (hf _).monotone (upper D hc)

/-- All channel identities, coordinates, and real calibration functions
can be forgotten once the highest comparisons have been recorded. -/
theorem ordinal (e : ℤ ≃ S) (q : I → Nat.Primes)
    (T : ∀ i, Z.v349236 (q i).val) (v : I → S → S → B)
    (f : I → S → ℝ → B) (hf : ∀ i x, StrictMono (f i x))
    (hv : ∀ i (a b : ℤ), a ≠ b → v i (e a) (e b) = f i (e a) (raw (T i) a b 0)) :
    represents (fun i => best (v i)) e q :=
  fun i => best_iff (T i) e (v i) (f i) (hf i) (hv i)

/-- No exact ties are needed if the entire sequence of offsets is supplied.
A different ruler is allowed for every pair after the errors are applied. -/
theorem peakIndex {a b : ℤ} (hne : a ≠ b) (w : ℕ → ℝ) (f : ℝ → B) (hf : StrictMono f)
    (hw : ∀ k, |w k - raw D a b k| ≤ 1/400) (k : ℕ) :
    (∀ j, j ≠ k → f (w j) < f (w k)) ↔ k = (b-a).natAbs.factorization p.val := by
  have det (j : ℕ) := readHeight D hne j (hw j)
  constructor
  · intro high
    by_contra ne
    have h := (det _).mpr rfl
    have g := high _ (Ne.symm ne)
    exact (not_le_of_gt g) (hf.monotone ((not_lt.mp (mt (det k).mp ne)).trans h.le))
  · rintro rfl j ne
    exact hf (lt_of_le_of_lt (not_lt.mp (mt (det j).mp ne)) ((det _).mpr rfl))

end Incidence
#print axioms Incidence.attained
#print axioms Incidence.lower
#print axioms Incidence.best_iff
#print axioms Incidence.ordinal
#print axioms Incidence.peakIndex
