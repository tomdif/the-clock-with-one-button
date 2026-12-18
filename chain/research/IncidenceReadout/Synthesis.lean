import Release
import Levels
import Erasure
import Ordinal
import Translations
import Misalignment

/-! One interval at one setting, followed by comparison alone.
Neither an origin nor an orientation enters the ring construction. -/
noncomputable section
open w357961 BranchContact IntegerLine
namespace Incidence
variable {S I : Type*} {E : I → S → S → Prop} {p : I → Nat.Primes}

/-- A property of the anonymous family of binary graphs. It names no coordinates. -/
def recoversRing (E : I → S → S → Prop) : Prop :=
  ∃ comm : ∀ x y : ShiftGroup E, x+y = y+x,
    @CanonicalRing (ShiftGroup E) (abelianGroup comm)

theorem classesOfIndependent (e : I → (ℤ ≃ S))
    (g : ∀ i (a b : ℤ), E i (e i a) (e i b) ↔
      (a : ZMod (p i).val) ≠ (b : ZMod (p i).val)) : localClasses E p := by
  intro i
  refine ⟨fun u => ((e i).symm u : ℤ), (ZMod.intCast_surjective (n:=(p i).val)).comp
    (e i).symm.surjective, ?_⟩
  intro a b
  simpa using g i ((e i).symm a) ((e i).symm b)

theorem recover [Infinite S] {e : ℤ ≃ S} (g : represents E e p) (all : Function.Surjective p) :
    (∀ i k, capacity (E i) k ↔ k = (p i).val) ∧
    (∀ a b, adjacent E (e a) (e b) ↔ Adj a b) ∧
    (∃ T, motion E T) ∧ recoversRing E := by
  have loc := classesOfIndependent (E:=E) (p:=p) (fun _ => e) g
  have ex : ∃ T, motion E T := ⟨_, motion_iff.mpr (stepOfChart g)⟩
  exact ⟨primeRecovered g, edges g all, ex, ringFromRelations loc all ex⟩

/-- Independent relabellings of the local observations admit a joint
numbering exactly when the binary results have a common motion. -/
theorem independent [Infinite S] {W : v359527} (q : I → Nat.Primes)
    (all : Function.Surjective q) (T : ∀ i, W.v349236 (q i).val)
    (e : I → (ℤ ≃ S)) (v : I → S → S → ℝ)
    (f : I → S → ℝ → ℝ) (hf : ∀ i x, StrictMono (f i x))
    (hv : ∀ i (a b : ℤ), a ≠ b → v i (e i a) (e i b) = f i (e i a) (raw (T i) a b 0)) :
    let A := fun i => best (v i)
    ((∃ U, motion A U) ↔ ∃ b : ℤ ≃ S, represents A b q) ∧
    ((∃ U, motion A U) → recoversRing A) := by
  let A := fun i => best (v i)
  have loc := classesOfIndependent (E:=A) (p:=q) e
    (fun i => best_iff (T i) (e i) (v i) (f i) (hf i) (hv i))
  have eq : (∃ U, motion A U) ↔ ∃ b : ℤ ≃ S, represents A b q := by
    simp only [motion_iff, alignment_iff loc]
  exact ⟨eq,ringFromRelations loc all⟩

/-- The same actual local measurements can be misregistered at the prime two.
Every individual local graph remains valid, yet no common motion exists. -/
theorem brokenMeasurement {W : v359527} (D : ∀ r : Nat.Primes, W.v349236 r.val) :
    let A := fun r => best fun a b => raw (D r) (Misalignment.swapAt r a) (Misalignment.swapAt r b) 0
    localClasses A id ∧ ¬ ∃ g, motion A g := by
  let A := fun r => best fun a b => raw (D r) (Misalignment.swapAt r a) (Misalignment.swapAt r b) 0
  have eq : A = Misalignment.crossed := by
    funext r
    let e := (Misalignment.swapAt r).symm
    let v := fun a b => raw (D r) (Misalignment.swapAt r a) (Misalignment.swapAt r b) 0
    have tr := best_iff (D r) e v (fun _ => id) (fun _ => strictMono_id)
      (by intro a b _; simp [e,v])
    funext a b
    apply propext
    have h := tr (Misalignment.swapAt r a) (Misalignment.swapAt r b)
    simp only [e,Equiv.symm_apply_apply] at h
    exact h
  change localClasses A id ∧ ¬ ∃ g, motion A g
  rw [eq]
  exact ⟨Misalignment.locallyCorrect,fun ⟨g,h⟩ =>
    Misalignment.noStep ⟨g,motion_iff.mp h⟩⟩

/-- The combined existence result uses the reassembled crossing theorem.
The quantification allows any permutation of the points and the prime channels
and any strictly increasing change of scale at each anchor in each channel. -/
theorem releasedIncidence :
    ∃ W : v359527, ∃ D : ∀ r : Nat.Primes, W.v349236 r.val,
      ∀ {S I : Type} [Infinite S] (e : ℤ ≃ S) (q : I → Nat.Primes), Function.Surjective q →
      ∀ (f : I → S → ℝ → ℝ), (∀ i x, StrictMono (f i x)) →
        let A := fun i => best fun x y => f i x (raw (D (q i)) (e.symm x) (e.symm y) 0)
        (∀ i k, capacity (A i) k ↔ k = (q i).val) ∧
        (∀ a b, adjacent A (e a) (e b) ↔ Adj a b) ∧
        (∃ T, motion A T) ∧ recoversRing A := by
  obtain ⟨W⟩ := BranchContact.realization
  let D := fun r : Nat.Primes => (W.w391324 r.2).some
  refine ⟨W,D,?_⟩
  intro S I _ e q all f hf
  let v := fun i x y => f i x (raw (D (q i)) (e.symm x) (e.symm y) 0)
  have h := ordinal e q (fun i => D (q i)) v f hf (by intro i a b _; simp [v])
  exact recover h all

/-- Recover the ring and all prime comparison channels from an infinite
connected two-regular simple graph alone. No prime family is assumed. -/
theorem intrinsic [Infinite S] {G : S → S → Prop} (h : Chain G) :
    adjacent (allAtoms G) = G ∧ recoversRing (allAtoms G) ∧
      ∀ x y, x ≠ y → ∃! k, capacity (finest G x y) k := by
  obtain ⟨e,q,g,back⟩ := fromChain h
  refine ⟨back,(recover g q.surjective).2.2.2,?_⟩
  have line := edges g q.surjective
  rw [back] at line
  intro x y ne
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  have char := distance line (show a ≠ b from fun t => ne (congrArg e t))
  exact ⟨_,(char _).mpr rfl,fun k hk => (char k).mp hk⟩

/-- Compare the original geometric peak with the purely graph-defined last
common level. The numerical tolerance applies before any change of scale. -/
theorem peakFromGraph {W : v359527} {r : Nat.Primes} (D : W.v349236 r.val)
    {e : ℤ ≃ S} {G : S → S → Prop} (line : ∀ a b, G (e a) (e b) ↔ Adj a b)
    {A : S → S → Prop} (atomA : atom G A) (sizeA : capacity A r.val)
    {a b : ℤ} (hne : a ≠ b) (w : ℕ → ℝ) (f : ℝ → ℝ) (hf : StrictMono f)
    (hw : ∀ j, |w j - raw D a b j| ≤ 1/400) (k : ℕ) :
    lastTogether G A k (e a) (e b) ↔ ∀ j, j ≠ k → f (w j) < f (w k) := by
  obtain ⟨q,rfl⟩ := (atom_iff line).mp atomA
  have eq : r = q := Subtype.ext ((size_of_residue e q.2.ne_zero _).mp sizeA)
  subst q
  exact (exponent_iff line r hne k).trans (peakIndex D hne w f hf hw k).symm

/-- The entire collection of distinct prime comparisons is recovered from
one graph. Its atom refinements give every offset peak at every prime. -/
theorem graphOnly [Infinite S] {e : ℤ ≃ S} (g : represents E e p) (all : Function.Surjective p) :
    let G := adjacent E
    (∀ R, atom G R ↔ ∃ i, R = E i) ∧
    recoversRing (allAtoms G) ∧
    (∀ a b : ℤ, a ≠ b → ∀ k, capacity (finest G (e a) (e b)) k ↔ k = (b-a).natAbs) ∧
    (∀ (W : v359527) (i : I) (D : W.v349236 (p i).val) (a b : ℤ), a ≠ b →
      ∀ k : ℕ, lastTogether G (E i) k (e a) (e b) ↔
        77/10000 < raw D a b k) := by
  have line := edges g all
  obtain ⟨q,rep,_⟩ := recoverAtoms line
  refine ⟨roundTrip g all,(recover rep q.surjective).2.2.2,fun _ _ h => distance line h,?_⟩
  intro W i D a b hne k
  have name : E i = residue e (p i).val := by
    funext x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact propext (by rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,g])
  rw [name,exponent_iff line _ hne k,raw]
  exact (readHeight D hne k (by rw [sub_self,abs_zero]; norm_num)).symm

theorem chainOfChart {G : S → S → Prop} {e : ℤ ≃ S}
    (line : ∀ a b, G (e a) (e b) ↔ Adj a b) : Chain G := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [line,line]
    unfold Adj
    omega
  · intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [line]
    unfold Adj
    omega
  · intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    refine ⟨e (a-1),e (a+1),e.injective.ne (by omega),?_⟩
    intro y
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [line,e.injective.eq_iff,e.injective.eq_iff]
    rfl
  · rintro A ⟨x,hx⟩ closed
    obtain ⟨a,rfl⟩ := e.surjective x
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨b,rfl⟩ := e.surjective y
    induction b using Int.inductionOn' (b := a) with
    | zero => exact hx
    | succ j _ ih => exact closed _ ih _ ((line _ _).mpr (.inr rfl))
    | pred j _ ih => exact closed _ ih _ ((line _ _).mpr (.inl rfl))

/-- A criterion for a family of anonymous comparisons, with no arithmetic
or choice of traversing permutation mentioned on the graph side. -/
theorem recognition [Infinite S] (E : I → S → S → Prop) :
    (Chain (adjacent E) ∧ ∀ R, atom (adjacent E) R ↔ ∃ i, R = E i) ↔
      ∃ (e : ℤ ≃ S) (q : I → Nat.Primes), Function.Surjective q ∧ represents E e q := by
  constructor
  · rintro ⟨ch,hs⟩
    obtain ⟨e,q,g,_⟩ := fromChain ch
    let j : I → {R // atom (adjacent E) R} := fun i => ⟨E i,(hs _).mpr ⟨i,rfl⟩⟩
    have onto : Function.Surjective j := by
      intro r
      obtain ⟨i,h⟩ := (hs r.val).mp r.2
      exact ⟨i,Subtype.ext h.symm⟩
    exact ⟨e,q ∘ j,q.surjective.comp onto,fun i => g (j i)⟩
  · rintro ⟨e,q,onto,g⟩
    exact ⟨chainOfChart (edges g onto),roundTrip g onto⟩

/-- End to end. One bit per pair determines the distinct channel graphs,
the canonical ring, all separations, and the peak locations. -/
theorem releasedRoundTrip :
    ∃ W : v359527, ∃ D : ∀ r : Nat.Primes, W.v349236 r.val,
      ∀ {S I : Type} [Infinite S] (e : ℤ ≃ S) (q : I → Nat.Primes), Function.Surjective q →
      ∀ (f : I → S → ℝ → ℝ), (∀ i x, StrictMono (f i x)) →
        let A := fun i => best fun x y => f i x (raw (D (q i)) (e.symm x) (e.symm y) 0)
        let G := adjacent A
        Chain G ∧ (∀ R, atom G R ↔ ∃ i, R = A i) ∧ recoversRing (allAtoms G) ∧
        (∀ a b : ℤ, a ≠ b → ∀ k, capacity (finest G (e a) (e b)) k ↔ k = (b-a).natAbs) ∧
        (∀ i (a b : ℤ), a ≠ b → ∀ k : ℕ, lastTogether G (A i) k (e a) (e b) ↔
          77/10000 < raw (D (q i)) a b k) := by
  obtain ⟨W,D,_⟩ := releasedIncidence
  refine ⟨W,D,?_⟩
  intro S I _ e q all f hf
  let v := fun i x y => f i x (raw (D (q i)) (e.symm x) (e.symm y) 0)
  have h := ordinal e q (fun i => D (q i)) v f hf (by intro i a b _; simp [v])
  obtain ⟨atms,ringH,distH,peaks⟩ := graphOnly h all
  exact ⟨chainOfChart (edges h all),atms,ringH,distH,fun i => peaks W i (D (q i))⟩

end Incidence
#print axioms Incidence.recover
#print axioms Incidence.independent
#print axioms Incidence.brokenMeasurement
#print axioms Incidence.releasedIncidence
#print axioms Incidence.intrinsic
#print axioms Incidence.peakFromGraph
#print axioms Incidence.graphOnly
#print axioms Incidence.chainOfChart
#print axioms Incidence.recognition
#print axioms Incidence.releasedRoundTrip
