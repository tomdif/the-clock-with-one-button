import Readings
open w357961 w357961.w911996 ClockWitness
noncomputable section
namespace BranchContact

private def back : Matrix R R ℤ := fun i j => match i,j with
  | .inl _, .inl _ => -1
  | .inr _, .inr _ => 0
  | _,_ => 1

private def basis : Matrix R R ℤ := fun i j => match i,j with
  | .inl _, .inl _ => 0
  | _,_ => 1

private def takeXY : Matrix C R ℤ := fun i j => match i,j with
  | .inr false, .inl _ | .inr true, .inr _ => 1
  | _,_ => 0

variable {Z : v359527} {x y z u : Mark} {s : ℝ} (h : Tripod Z x y z u s)
  (p : Nat.Primes)
include h

theorem lineLow (t : ℝ) : 0 ≤ Z.Δ p.val (line x y z 1 t) := by
  have f := (Z.model.w025881 p.2).w727006
  have g := f.w387134 (goodLine h 1 t) (goodSingle h.az 0)
    (Equiv.refl Unit) (fun _ => .inl ()) (by intros; simp [line,single,v930599])
    (fun _ => rfl) (fun _ => le_rfl)
  unfold single at g
  rw [f.diag _ _ (fun _ => h.az)] at g
  simpa using g

theorem linePair (t : ℝ) : call (2*s) 0 + t ≤ Z.Δ p.val (line x y z 1 t) := by
  rw [← firstPair h p]
  exact (Z.model.w025881 p.2).w727006.w387134 (goodLine h 1 t) (w372783 h.ax h.ay t t)
    (Equiv.refl Unit) Sum.inr (by intros; simp [v224196,line]) (fun _ => rfl)
    (by intro b; cases b <;> exact le_rfl)

theorem planePair (t : ℝ) : call (2*s) 0 + t ≤ Z.Δ p.val (plane x y z 1 t) := by
  have f := (Z.model.w025881 p.2).w727006
  have g := f.w881442 _ _ _ (goodSingle h.az 0) (w372783 h.ax h.ay t t) (goodPlane h 1 t)
  rw [f.add _ _ (goodSingle h.az 0) (w372783 h.ax h.ay t t), firstPair h p,
    show Z.Δ p.val (single z 0) = 0 by
      unfold single
      rw [f.diag _ _ (fun _ => h.az)]
      simp, zero_add] at g
  exact g

theorem planeBasis (t : ℝ) : 2*t ≤ Z.Δ p.val (plane x y z 1 t) := by
  have f := (Z.model.w025881 p.2).w727006
  have ok : ∀ j : R, (Sum.elim (fun _ => x) (fun _ => y) j).v818032 := by
    rintro (_|_)
    · exact h.ax
    · exact h.ay
  have a : back*basis = 1 := by
    ext (i|i) (j|j) <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,back,basis]
  have b : basis*back = 1 := by
    ext (i|i) (j|j) <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,back,basis]
  have g := f.mono _ _ back basis takeXY (goodPlane h 1 t) (w120854 ok (fun _ => t)) a b
    (by
      ext (i|i) (j|j) <;>
        simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool] <;>
        simp [v930599,back,plane,single,v224196,v108763,Matrix.fromBlocks,takeXY])
    (by
      rintro (_|b) (_|_) <;> try cases b
      all_goals simp [takeXY,plane,single,v108763,v930599,v224196])
  rw [f.diag _ _ ok] at g
  simpa [Fintype.sum_sum_type, two_mul] using g

theorem away (t : ℝ) (ht : 1 ≤ |t|) : score Z p x y z 1 t ≤ 2*s^2 := by
  rw [expanded h p (by decide : (1:ℕ) ≠ 0)]
  simp only [nu, Nat.cast_one, padicValInt.one, Nat.cast_zero, sub_zero]
  rcases le_total 0 t with a|a
  · rw [abs_of_nonneg a] at ht
    linarith only [tail ht s, linePair h p t, planeBasis h p t]
  · rw [abs_of_nonpos a] at ht
    have g := reverseCall Z p h.ax h.ay t
    rw [h.xy] at g
    linarith only [g, tail ht s, lineLow h p t, planePair h p t]

end BranchContact
#print axioms BranchContact.away
