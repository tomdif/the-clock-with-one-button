import Alignment

/-! Forget all the channels and retain only the neighbor graph. Its invariant
partitions form the divisibility order, with the prime tests as its atoms.
A relation records when two points are in *different* classes. -/
noncomputable section
open IntegerLine
namespace Incidence
variable {S I : Type*} {G R : S → S → Prop} {e : ℤ ≃ S}

def invariantTest (G R : S → S → Prop) : Prop :=
  Equivalence (fun x y => ¬ R x y) ∧
  ∀ t : Equiv.Perm S, (∀ x y, G (t x) (t y) ↔ G x y) →
    ∀ x y, R (t x) (t y) ↔ R x y

def atom (G R : S → S → Prop) : Prop :=
  invariantTest G R ∧ (∃ x y, R x y) ∧
    ∀ P : S → S → Prop, invariantTest G P → (∃ x y, P x y) → P ≤ R → P = R

def residue (e : ℤ ≃ S) (n : ℕ) (x y : S) : Prop :=
  (e.symm x : ZMod n) ≠ (e.symm y : ZMod n)

theorem residue_iff (e : ℤ ≃ S) (n : ℕ) (a b : ℤ) :
    residue e n (e a) (e b) ↔ ¬ n ∣ (b-a).natAbs := by
  simp only [residue, Equiv.symm_apply_apply, ne_eq,
    ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd]

theorem residue_le (e : ℤ ≃ S) (n m : ℕ) :
    residue e n ≤ residue e m ↔ n ∣ m := by
  constructor
  · intro h
    by_contra bad
    have no : ¬ n ∣ ((m:ℤ)-0).natAbs := by simpa using bad
    have f := (residue_iff e m 0 m).mp (h _ _ ((residue_iff e n 0 m).mpr no))
    exact f (by simp)
  · intro d x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [residue_iff, residue_iff]
    exact fun h hm => h (dvd_trans d hm)

theorem residue_inj (e : ℤ ≃ S) : Function.Injective (residue e) := by
  intro n m eq
  exact Nat.dvd_antisymm ((residue_le e n m).mp eq.le) ((residue_le e m n).mp eq.ge)

theorem active (e : ℤ ≃ S) (n : ℕ) :
    (∃ x y, residue e n x y) ↔ n ≠ 1 := by
  constructor
  · rintro ⟨x,y,h⟩ rfl
    exact h (Subsingleton.elim _ _)
  · intro h
    exact ⟨e 0,e 1,(residue_iff e n 0 1).mpr (by simpa using h)⟩

private theorem diffInvariant (f : ℤ → ℤ) (hin : Function.Injective f)
    (step : ∀ j, Adj (f j) (f (j+1))) (a b : ℤ) :
    (f b - f a).natAbs = (b-a).natAbs := by
  have dir := step 0
  rw [zero_add] at dir
  rcases dir with d|d
  · let g := fun j => f 0 - f j
    have gi : Function.Injective g := by
      intro x y he
      apply hin
      dsimp [g] at he
      omega
    have gs : ∀ j, Adj (g j) (g (j+1)) := by
      intro j
      have u := step j
      unfold Adj at u ⊢
      dsimp [g]
      omega
    have k := rigid gi gs (by simp [g]) (by dsimp [g]; omega)
    have t := k a
    have u := k b
    dsimp [g] at t u
    omega
  · let g := fun j => f j - f 0
    have gi : Function.Injective g := by
      intro x y he
      apply hin
      dsimp [g] at he
      omega
    have gs : ∀ j, Adj (g j) (g (j+1)) := by
      intro j
      have u := step j
      unfold Adj at u ⊢
      dsimp [g]
      omega
    have k := rigid gi gs (by simp [g]) (by dsimp [g]; omega)
    have t := k a
    have u := k b
    dsimp [g] at t u
    omega

theorem invariant_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) :
    invariantTest G R ↔ ∃ n, R = residue e n := by
  constructor
  · rintro ⟨eqv,h⟩
    let s : Setoid S := ⟨_,eqv⟩
    let c : ℤ → Quotient s := fun a => Quotient.mk s (e a)
    have same (a b : ℤ) : c a = c b ↔ ¬ R (e a) (e b) := Quotient.eq
    have onto : Function.Surjective c := by
      intro y
      obtain ⟨x,rfl⟩ := Quotient.exists_rep y
      obtain ⟨a,rfl⟩ := e.surjective x
      exact ⟨a,rfl⟩
    have auto : ∀ x y, G (successor e x) (successor e y) ↔ G x y := by
      intro x y
      obtain ⟨a,rfl⟩ := e.surjective x
      obtain ⟨b,rfl⟩ := e.surjective y
      rw [shift,shift,line,line]
      unfold Adj
      omega
    have sh (a b : ℤ) : c (a+1) = c (b+1) ↔ c a = c b := by
      rw [same,same,← shift,← shift,h _ auto]
    refine ⟨Nat.card (Quotient s),?_⟩
    funext x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    apply propext
    rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,ne_eq,← cycle c onto sh,same,not_not]
  · rintro ⟨n,rfl⟩
    constructor
    · simp only [residue, ne_eq, not_not]
      exact ⟨fun _ => rfl,fun h => h.symm,fun a b => a.trans b⟩
    intro t ht x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    let f := (e.trans t).trans e.symm
    have eq (j : ℤ) : e (f j) = t (e j) := by simp [f]
    have step (j : ℤ) : Adj (f j) (f (j+1)) := by
      rw [← line,eq,eq,ht,line]
      exact .inr rfl
    rw [← eq, ← eq, residue_iff,residue_iff,diffInvariant _ f.injective step]

theorem atom_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) :
    atom G R ↔ ∃ p : Nat.Primes, R = residue e p.val := by
  constructor
  · rintro ⟨h,ne,hmin⟩
    obtain ⟨n,rfl⟩ := (invariant_iff line).mp h
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ((active e n).mp ne)
    exact ⟨⟨p,hp⟩,(hmin (residue e p) ((invariant_iff line).mpr ⟨_,rfl⟩)
      ((active e p).mpr hp.ne_one) ((residue_le e p n).mpr d)).symm⟩
  · rintro ⟨p,rfl⟩
    refine ⟨(invariant_iff line).mpr ⟨_,rfl⟩,(active e _).mpr p.2.ne_one,?_⟩
    intro P hp ne le
    obtain ⟨n,rfl⟩ := (invariant_iff line).mp hp
    have d := (residue_le e n p.val).mp le
    have eq := ((Nat.dvd_prime p.2).mp d).resolve_left ((active e n).mp ne)
    rw [eq]

/-- Erase all channel identities. The set of distinct comparisons can be recovered
exactly from a single graph, without naming any prime in the reconstruction. -/
theorem roundTrip {E : I → S → S → Prop} {p : I → Nat.Primes}
    (g : represents E e p) (all : Function.Surjective p) (R : S → S → Prop) :
    atom (adjacent E) R ↔ ∃ i, R = E i := by
  have name (i : I) : E i = residue e (p i).val := by
    funext x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact propext (by rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,g])
  rw [atom_iff (edges g all)]
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨i,rfl⟩ := all q
    exact ⟨i,(name i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨p i,name i⟩

end Incidence
#print axioms Incidence.residue_le
#print axioms Incidence.residue_inj
#print axioms Incidence.invariant_iff
#print axioms Incidence.atom_iff
#print axioms Incidence.roundTrip
