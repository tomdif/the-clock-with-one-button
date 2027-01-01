import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
An elementary version living entirely on a finite dial. A is an additive
group of positions. Take the two axes and the diagonal in A × A. The upper
mark is the whole plane and the lower mark is the diagonal. Two buttons
act on both components and give their difference by graph transfer.
-/
noncomputable section
namespace FiniteDial
variable {A : Type*} [AddCommGroup A] (f g : A →+ A)

/-- The class of a point modulo the diagonal and the two-coordinate image. -/
def shadow : A × A →+ A ⧸ (g-f).range :=
  (QuotientAddGroup.mk' (g-f).range).comp
    ((AddMonoidHom.fst A A) - (AddMonoidHom.snd A A))

theorem onto : Function.Surjective (shadow f g) := by
  intro z
  induction z using QuotientAddGroup.induction_on with
  | _ x => exact ⟨(x,0),by simp [shadow]⟩

theorem membership (x y : A) :
    (x,y) ∈ (shadow f g).ker ↔
      ∃ w u v : A, x = w + (g u - f u) ∧ y = w + (g v - f v) := by
  change (QuotientAddGroup.mk (x-y) : A ⧸ (g-f).range) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨a,ha⟩
    change g a - f a = x-y at ha
    exact ⟨y,a,0,by rw [ha]; abel,by simp⟩
  · rintro ⟨w,u,v,rfl,rfl⟩
    exact ⟨u-v,by simp only [AddMonoidHom.sub_apply,map_sub]; abel⟩

theorem count [Finite A] :
    Nat.card ((A × A) ⧸ (shadow f g).ker) = Nat.card {x : A // g x = f x} := by
  have e := QuotientAddGroup.quotientKerEquivOfSurjective (shadow f g) (onto f g)
  rw [Nat.card_congr e.toEquiv]
  have h := (g-f).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (g-f)).toEquiv] at h
  have c : Nat.card (A ⧸ (g-f).range) = Nat.card (g-f).ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(g-f).range))
    rw [← (g-f).range.card_eq_card_quotient_mul_card_addSubgroup, mul_comm]
    exact h
  rw [c]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
    change (g x - f x = 0) ↔ _
    exact sub_eq_zero))

end FiniteDial
#print axioms FiniteDial.onto
#print axioms FiniteDial.membership
#print axioms FiniteDial.count
