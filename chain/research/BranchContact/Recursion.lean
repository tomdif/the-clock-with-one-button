import IntegerLine
noncomputable section
namespace IntegerLine

variable {S : Type*} {E : S → S → Prop} {o e : S} (A : Chart E o e)

def Chart.next (C : Chart E o e) (a : S) := C.point (C.point.symm a + 1)

structure Laws (next : S → S) (o : S) (plus times : S → S → S) : Prop where
  addZero : ∀ a, plus a o = a
  addNext : ∀ a b, plus a (next b) = next (plus a b)
  mulZero : ∀ a, times a o = o
  mulNext : ∀ a b, times a (next b) = plus (times a b) a

theorem laws : Laws A.next o A.add A.mul := by
  have h : A.point.symm o = 0 := A.point.symm_apply_eq.mpr A.zero.symm
  constructor
  · intro a
    simp [Chart.add,h]
  · intro a b
    simp [Chart.add,Chart.next,add_assoc]
  · intro a
    simp [Chart.mul,h,A.zero]
  · intro a b
    simp [Chart.add,Chart.mul,Chart.next,mul_add]

theorem uniqueLaws {plus times : S → S → S} (h : Laws A.next o plus times) :
    plus = A.add ∧ times = A.mul := by
  have step (i : ℤ) : A.next (A.point i) = A.point (i+1) := by simp [Chart.next]
  have add (a : S) (i : ℤ) :
      A.point.symm (plus a (A.point i)) = A.point.symm a + i := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => simp [A.zero,h.addZero]
    | succ k _ ih =>
      rw [← step, h.addNext, Chart.next, Equiv.symm_apply_apply, ih, add_assoc]
    | pred k _ ih =>
      have v := h.addNext a (A.point (k-1))
      rw [step,sub_add_cancel] at v
      rw [v,Chart.next,Equiv.symm_apply_apply] at ih
      omega
  have ap : plus = A.add := by
    funext a b
    apply A.point.symm.injective
    simpa [Chart.add] using add a (A.point.symm b)
  have mul (a : S) (i : ℤ) :
      A.point.symm (times a (A.point i)) = A.point.symm a * i := by
    induction i using Int.inductionOn' (b := 0) with
    | zero =>
      rw [A.zero,h.mulZero,mul_zero]
      exact A.point.symm_apply_eq.mpr A.zero.symm
    | succ k _ ih =>
      rw [← step,h.mulNext,ap,Chart.add,Equiv.symm_apply_apply,ih,mul_add,mul_one]
    | pred k _ ih =>
      have v := h.mulNext a (A.point (k-1))
      rw [step,sub_add_cancel] at v
      rw [v,ap,Chart.add,Equiv.symm_apply_apply] at ih
      rw [mul_sub, mul_one]
      omega
  refine ⟨ap,?_⟩
  funext a b
  apply A.point.symm.injective
  simpa [Chart.mul] using mul a (A.point.symm b)

end IntegerLine
#print axioms IntegerLine.laws
#print axioms IntegerLine.uniqueLaws
