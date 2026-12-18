import Shadows

/-! The neighbor graph determines the missing comparisons and an independent
readout of all integer distances by the sizes of invariant quotients. -/
noncomputable section
open IntegerLine
namespace Incidence
variable {S : Type*} {G : S → S → Prop} {e : ℤ ≃ S}

def allAtoms (G : S → S → Prop) : {R // atom G R} → S → S → Prop := fun i => i.val

/-- A bare chain gives all prime channels and each occurs exactly once. -/
theorem recoverAtoms (line : ∀ a b, G (e a) (e b) ↔ Adj a b) :
    ∃ q : {R // atom G R} ≃ Nat.Primes, represents (allAtoms G) e q ∧ adjacent (allAtoms G) = G := by
  have pick : ∀ i : {R // atom G R}, ∃ p : Nat.Primes, i.val = residue e p.val :=
    fun i => (atom_iff line).mp i.2
  choose p hp using pick
  have inj : Function.Injective p := by
    intro i j h
    apply Subtype.ext
    rw [hp,h,hp]
  have onto : Function.Surjective p := by
    intro r
    let j : {R // atom G R} := ⟨residue e r.val,(atom_iff line).mpr ⟨r,rfl⟩⟩
    exact ⟨j,Subtype.ext (residue_inj e (hp j).symm)⟩
  have g : represents (allAtoms G) e p := by
    intro i a b
    rw [allAtoms, hp, residue, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨Equiv.ofBijective p ⟨inj,onto⟩,g,?_⟩
  funext x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  exact propext ((edges g onto a b).trans (line a b).symm)

theorem fromChain [Infinite S] (h : Chain G) :
    ∃ (e : ℤ ≃ S) (q : {R // atom G R} ≃ Nat.Primes),
      represents (allAtoms G) e q ∧ adjacent (allAtoms G) = G := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨y,_,_,hey⟩ := h.two x
  obtain ⟨A⟩ := IntegerLine.coordinate h ((hey y).mpr (.inl rfl))
  exact ⟨A.point,recoverAtoms A.edge⟩

/-- The finest invariant partition identifying x and y. The use of an existential
means that this test distinguishes u and v if any eligible partition can. -/
def finest (G : S → S → Prop) (x y u v : S) : Prop :=
  ∃ P, invariantTest G P ∧ ¬ P x y ∧ P u v

theorem finest_eq (line : ∀ a b, G (e a) (e b) ↔ Adj a b) (a b : ℤ) :
    finest G (e a) (e b) = residue e (b-a).natAbs := by
  funext u v
  apply propext
  constructor
  · rintro ⟨P,h,n,hP⟩
    obtain ⟨m,rfl⟩ := (invariant_iff line).mp h
    rw [residue_iff,not_not] at n
    exact ((residue_le e _ _).mpr n) u v hP
  · intro h
    exact ⟨_,(invariant_iff line).mpr ⟨_,rfl⟩,
      fun v => ((residue_iff e _ a b).mp v) (dvd_refl _),h⟩

theorem size_of_residue (e : ℤ ≃ S) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    capacity (residue e n) k ↔ k = n := by
  have : NeZero n := ⟨hn⟩
  have test (l : ℕ) : fits (residue e n) l ↔ l ≤ n := by
    constructor
    · rintro ⟨f,h⟩
      let a : Fin l → ZMod n := fun j => e.symm (f j)
      have inj : Function.Injective a := by
        intro i j eq
        exact of_not_not (fun ne => h i j ne eq)
      have card := Fintype.card_le_of_injective a inj
      simpa only [Fintype.card_fin,ZMod.card] using card
    · intro bound
      refine ⟨fun j => e j.val,?_⟩
      intro i j ne
      rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Int.cast_natCast,Int.cast_natCast]
      intro eq
      have w := congrArg (fun x : ZMod n => x.val) eq
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt bound),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt bound)] at w
      exact ne (Fin.ext w)
  rw [capacity, test, test]
  omega

theorem distance (line : ∀ a b, G (e a) (e b) ↔ Adj a b) {a b : ℤ} (hne : a ≠ b) (k : ℕ) :
    capacity (finest G (e a) (e b)) k ↔ k = (b-a).natAbs := by
  rw [finest_eq line, size_of_residue _ (by omega : (b-a).natAbs ≠ 0)]

end Incidence
#print axioms Incidence.recoverAtoms
#print axioms Incidence.fromChain
#print axioms Incidence.finest_eq
#print axioms Incidence.size_of_residue
#print axioms Incidence.distance
