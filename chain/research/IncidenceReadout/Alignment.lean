import Decoding
import Cycle

/-! The synchronization condition is intrinsic to the unlabelled comparisons. -/
noncomputable section
open IntegerLine
namespace Incidence
variable {S I : Type*}

/-- The local assumption permits a completely different partition for each channel. -/
def localClasses (E : I → S → S → Prop) (p : I → Nat.Primes) : Prop :=
  ∀ i, ∃ c : S → ZMod (p i).val, Function.Surjective c ∧
    ∀ a b, E i a b ↔ c a ≠ c b

def commonStep (E : I → S → S → Prop) (T : Equiv.Perm S) : Prop :=
  transitiveStep T ∧ ∀ i a b, E i (T a) (T b) ↔ E i a b

variable {E : I → S → S → Prop} {p : I → Nat.Primes} {T : Equiv.Perm S}

def orbitChart [Infinite S] (T : Equiv.Perm S) (h : transitiveStep T) (x : S) : ℤ ≃ S :=
  Equiv.ofBijective _ (orbitBijective T h x)

theorem nextOrbit [Infinite S] (h : transitiveStep T) (x : S) (n : ℤ) :
    orbitChart T h x (n+1) = T (orbitChart T h x n) := by
  change (T^(n+1)) x = T ((T^n) x)
  rw [add_comm n, zpow_add, zpow_one]
  rfl

theorem align [Infinite S] (loc : localClasses E p) (h : commonStep E T) (x : S) :
    represents E (orbitChart T h.1 x) p := by
  intro i a b
  let e := orbitChart T h.1 x
  obtain ⟨c,onto,hc⟩ := loc i
  have f (j k : ℤ) :
      (c ∘ e) (j+1) = (c ∘ e) (k+1) ↔ (c ∘ e) j = (c ∘ e) k := by
    have d := h.2 i (e j) (e k)
    rw [hc, hc] at d
    simp only [Function.comp_apply, e, nextOrbit]
    exact not_iff_not.mp d
  have v := cycle (c ∘ e) (onto.comp e.surjective) f a b
  rw [Nat.card_zmod] at v
  rw [hc]
  exact not_congr v

def successor (e : ℤ ≃ S) : Equiv.Perm S := (e.symm.trans (Equiv.addRight (1 : ℤ))).trans e

theorem shift (e : ℤ ≃ S) (n : ℤ) : successor e (e n) = e (n+1) := by
  simp [successor]

theorem stepOfChart {e : ℤ ≃ S} (h : represents E e p) : commonStep E (successor e) := by
  have orbit (a n : ℤ) : ((successor e)^n) (e a) = e (a+n) := by
    induction n using Int.inductionOn' (b := 0) with
    | zero => simp
    | succ k _ ih =>
      rw [add_comm k (1:ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, shift]
      congr 1
      omega
    | pred k _ ih =>
      apply (successor e).injective
      have H : successor e * (successor e)^(k-1) = (successor e)^k := by
        calc
          _ = (successor e)^((1:ℤ)+(k-1)) := by rw [zpow_add, zpow_one]
          _ = _ := by rw [show 1+(k-1) = k by omega]
      rw [← Equiv.Perm.mul_apply, H, ih, shift]
      congr 1
      omega
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact ⟨b-a, by rw [orbit,show a+(b-a) = b by omega]⟩
  · intro i x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [shift,shift,h,h]
    simp

theorem alignment_iff [Infinite S] (loc : localClasses E p) :
    (∃ T, commonStep E T) ↔ ∃ e : ℤ ≃ S, represents E e p := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    exact ⟨_,align loc h x⟩
  · rintro ⟨e,g⟩
    exact ⟨_,stepOfChart g⟩

theorem backwards (h : commonStep E T) : commonStep E T⁻¹ := by
  constructor
  · intro x y
    obtain ⟨n,hn⟩ := h.1 x y
    refine ⟨-n,?_⟩
    rw [zpow_neg, inv_zpow, inv_inv]
    exact hn
  · intro i a b
    simpa using (h.2 i (T⁻¹ a) (T⁻¹ b)).symm

theorem orbitZero [Infinite S] (h : transitiveStep T) (x : S) : orbitChart T h x 0 = x := by
  change (T^(0:ℤ)) x = x
  simp
theorem orbitOne [Infinite S] (h : transitiveStep T) (x : S) : orbitChart T h x 1 = T x := by
  change (T^(1:ℤ)) x = T x
  simp

theorem stepUnique [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    {U : Equiv.Perm S} (h : commonStep E T) (k : commonStep E U) {x : S} (eq : T x = U x) :
    T = U := by
  have e := numberingUnique (align loc h x) all (align loc k x)
    (by rw [orbitZero,orbitZero]) (by rw [orbitOne,orbitOne,eq])
  ext y
  obtain ⟨n,rfl⟩ := (orbitChart T h.1 x).surjective y
  rw [← nextOrbit, e, nextOrbit]

theorem neighborsOf [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) (x y : S) :
    adjacent E x y ↔ y = T⁻¹ x ∨ y = T x := by
  obtain ⟨n,rfl⟩ := (orbitChart T h.1 x).surjective y
  have e := edges (align loc h x) all 0 n
  rw [orbitZero] at e
  have neg : orbitChart T h.1 x (0-1) = T⁻¹ x := by
    change (T^((0:ℤ)-1)) x = T⁻¹ x
    simp
  rw [e,← neg,← orbitOne h.1 x]
  simp only [Equiv.apply_eq_iff_eq, Adj, zero_add]

/-- An intrinsic recognition test for a single directed step. -/
theorem fromEdge [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) (x y : S) :
    adjacent E x y ↔ ∃! U, commonStep E U ∧ U x = y := by
  constructor
  · intro a
    have ex : ∃ U, commonStep E U ∧ U x = y := by
      rcases (neighborsOf loc all h x y).mp a with e|e
      · exact ⟨_,backwards h,e.symm⟩
      · exact ⟨_,h,e.symm⟩
    obtain ⟨U,k,e⟩ := ex
    exact ⟨U, ⟨k,e⟩, fun V v => stepUnique loc all v.1 k (v.2.trans e.symm)⟩
  · rintro ⟨U,⟨k,rfl⟩,_⟩
    exact (neighborsOf loc all k x _).mpr (.inr rfl)

theorem exactlyTwo [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) {U : Equiv.Perm S} (k : commonStep E U) :
    U = T ∨ U = T⁻¹ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  have a := (neighborsOf loc all k x _).mpr (.inr rfl)
  rcases (neighborsOf loc all h x _).mp a with e|e
  · exact Or.inr (stepUnique loc all k (backwards h) e)
  · exact Or.inl (stepUnique loc all k h e)

end Incidence
#print axioms Incidence.alignment_iff
#print axioms Incidence.stepUnique
#print axioms Incidence.fromEdge
#print axioms Incidence.exactlyTwo
