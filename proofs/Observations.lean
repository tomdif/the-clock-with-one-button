import Packing
import Mathlib.NumberTheory.SumFourSquares

/-! Arithmetic observables stated on the unmarked space. -/
open CircleIntegerGeometry
noncomputable section
namespace Motion
variable {X : Type*} [MetricSpace X]

/-- A motion is erased when the transformed motion fixes every state. -/
def Erased (F : Rule X) := {u : Shift X | ∀ x : X, (F.val u).val x = x}

/-- An order test using the two relations alone. -/
def Before (F G : Rule X) :=
  ∃ a b c d aa bb cc dd p q r : Rule X, Times a a aa ∧ Times b b bb ∧ Times c c cc ∧
    Times d d dd ∧ Plus aa bb p ∧ Plus p cc q ∧ Plus q dd r ∧ Plus F r G

theorem order_test {n : Rule X ≃ ℤ} (h : Reads n) (F G : Rule X) :
    Before F G ↔ n F ≤ n G := by
  simp only [Before, h.1, h.2]
  constructor
  · rintro ⟨a,b,c,d,aa,bb,cc,dd,p,q,r,ha,hb,hc,hd,hp,hq,hr,hg⟩
    rw [hr, hq, hp, ha, hb, hc, hd] at hg
    nlinarith [sq_nonneg (n a), sq_nonneg (n b), sq_nonneg (n c), sq_nonneg (n d)]
  intro le
  obtain ⟨a,b,c,d,sum⟩ := Nat.sum_four_squares (n G - n F).toNat
  have eq := congrArg (fun v : ℕ => (v:ℤ)) sum
  simp only [Nat.cast_add, Nat.cast_pow, Int.toNat_of_nonneg (sub_nonneg.mpr le)] at eq
  let A := (a:ℤ)^2
  let B := (b:ℤ)^2
  let C := (c:ℤ)^2
  let D := (d:ℤ)^2
  refine ⟨n.symm a,n.symm b,n.symm c,n.symm d,n.symm A,n.symm B,n.symm C,n.symm D,
    n.symm (A+B),n.symm (A+B+C),n.symm (A+B+C+D),?_⟩
  simp only [Equiv.apply_symm_apply, A, B, C, D, pow_two, true_and]
  linarith

theorem circle_divisibility (a b : ℤ) :
    a ∣ b ↔ ∀ x : S1, a • x = 0 → b • x = 0 := by
  constructor
  · rintro ⟨k,rfl⟩ x hx
    rw [mul_comm, mul_smul, hx, smul_zero]
  intro inc
  by_cases h : a = 0
  · have e : endOfInt b = endOfInt 0 := by
      apply CircleEnd.ext_fun
      intro x
      rw [endOfInt_apply, endOfInt_apply, zero_smul]
      exact inc x (by rw [h, zero_smul])
    rw [endOfInt_injective e]
    exact dvd_zero _
  have ha : (a:ℝ) ≠ 0 := by exact_mod_cast h
  have hit : a • circleMk ((a:ℝ)⁻¹) = 0 := by
    rw [← map_zsmul, zsmul_eq_mul, mul_inv_cancel₀ ha, circleMk_one]
  have hit' := inc _ hit
  rw [← map_zsmul, zsmul_eq_mul, circleMk_eq_zero_iff] at hit'
  obtain ⟨k,hk⟩ := hit'
  refine ⟨k, ?_⟩
  have : (b:ℝ) = (a:ℝ) * (k:ℝ) := by rw [hk, mul_left_comm, mul_inv_cancel₀ ha, mul_one]
  exact_mod_cast this
/-- The numerical reading in any chart is the same one. -/
theorem power_formula (e : X ≃ᵢ S1) (tr : Travel X)
    {n : Rule X ≃ ℤ} (hn : Reads n) (F : Rule X) :
    readRule e tr F = endOfInt (n F) := by
  obtain ⟨φ, he⟩ := circleEnd_ringEquiv_int
  let m := (Equiv.ofBijective _ (reads_all e tr)).trans φ.toEquiv
  have hm : Reads m := by
    constructor
    · intro A B C
      change Plus A B C ↔ φ (readRule e tr C) = φ (readRule e tr A) + φ (readRule e tr B)
      rw [plus_iff e tr, ← map_add, φ.injective.eq_iff]
    intro A B C
    change Times A B C ↔ φ (readRule e tr C) = φ (readRule e tr A) * φ (readRule e tr B)
    rw [times_iff e tr, ← map_mul, φ.injective.eq_iff]
  rw [unique_label n m hn hm, ← he]
  exact (φ.symm_apply_apply _).symm

lemma erase_test (e : X ≃ᵢ S1) (tr : Travel X) {n : Rule X ≃ ℤ}
    (hn : Reads n) (F : Rule X) (u : Shift X) :
    u ∈ Erased F ↔ n F • amount e u = 0 := by
  have eq := read_amount e tr F u
  rw [power_formula e tr hn, endOfInt_apply] at eq
  rw [eq]
  constructor
  · intro h
    rw [amount, h, e.apply_symm_apply]
  intro h x
  apply e.injective
  rw [shift_formula e tr, h, zero_add]

theorem erased_card (e : X ≃ᵢ S1) (tr : Travel X) {n : Rule X ≃ ℤ}
    (hn : Reads n) (F : Rule X) (hF : n F ≠ 0) :
    Nat.card (Erased F) = (n F).natAbs := by
  let s : Shift X ≃ S1 := ⟨amount e, turn e, turn_amount e tr, amount_turn e⟩
  let k := (endOfInt (n F)).hom.toAddMonoidHom.ker
  have q : ↥(Erased F) ≃ ↥k :=
    Equiv.subtypeEquiv s (fun u => erase_test e tr hn F u)
  exact (Nat.card_congr q).trans ((circleEnd_ker_card (n F)).1 hF).2

theorem erase_divides (e : X ≃ᵢ S1) (tr : Travel X) {n : Rule X ≃ ℤ}
    (hn : Reads n) (F G : Rule X) : Erased F ⊆ Erased G ↔ n F ∣ n G := by
  rw [circle_divisibility]
  constructor
  · intro h x hx
    have eq := h (show turn e x ∈ Erased F by rw [erase_test e tr hn, amount_turn]; exact hx)
    rwa [erase_test e tr hn, amount_turn] at eq
  intro h u hu
  exact (erase_test e tr hn _ _).mpr (h _ ((erase_test e tr hn _ _).mp hu))

/-- The combined statement uses only metric assumptions. -/
theorem arithmetic [CompactSpace X] (sc : Span X) (tr : Travel X)
    (mob : Mobile X) (cap : Budget X) :
    Nonempty (X ≃ᵢ S1) ∧
    ∃! n : Rule X ≃ ℤ, Reads n ∧
      (∀ F, n F ≠ 0 → Nat.card (Erased F) = (n F).natAbs) ∧
      (∀ F G, Erased F ⊆ Erased G ↔ n F ∣ n G) ∧
      (∀ F G, Before F G ↔ n F ≤ n G) := by
  obtain ⟨⟨e⟩,n,hn,_⟩ := reconstruction sc tr mob cap
  exact ⟨⟨e⟩, n, ⟨hn, erased_card e tr hn, erase_divides e tr hn, order_test hn⟩,
    fun m hm => unique_label m n hm.1 hn⟩

#print axioms order_test
#print axioms circle_divisibility
#print axioms power_formula
#print axioms erased_card
#print axioms erase_divides
#print axioms arithmetic
end Motion
