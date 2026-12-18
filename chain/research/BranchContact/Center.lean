import Readings
open w357961 w357961.w911996 ClockWitness
noncomputable section
namespace BranchContact

/-! Each comparison starts with three independent pairs (x,u), (y,u), (z,u).
The new top columns are differences of copies of u. The bottom block is
one of the two three-input readings. -/
set_option maxHeartbeats 1800000

private def src (x y z u : Mark) (t : ℝ) :=
  (v908891 x u t).v078602 ((v908891 y u t).v078602 (v908891 z u t))

private def twins (u : Mark) (t : ℝ) : Test R R :=
  v930599 (fun _ => u) (fun _ => t)

private def rowsA : Matrix ((Unit ⊕ Unit) ⊕ Unit) (Unit ⊕ (Unit ⊕ Unit)) ℤ :=
  (Sum.elim (Sum.elim (fun _ => (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 1)
    (fun _ => 0))))
    (fun _ => (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0)
    (fun _ => 1)))))
    (fun _ => (Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 1)
    (fun _ => 1)))))

private def invA : Matrix (Unit ⊕ (Unit ⊕ Unit)) ((Unit ⊕ Unit) ⊕ Unit) ℤ :=
  (Sum.elim (fun _ => (Sum.elim (Sum.elim (fun _ => -1)
    (fun _ => -1))
    (fun _ => 1)))
    (Sum.elim (fun _ => (Sum.elim (Sum.elim (fun _ => 1)
    (fun _ => 0))
    (fun _ => 0)))
    (fun _ => (Sum.elim (Sum.elim (fun _ => 0)
    (fun _ => 1))
    (fun _ => 0)))))

private def colsA : Matrix (Bool ⊕ (Bool ⊕ Bool)) ((Unit ⊕ Unit) ⊕ (Unit ⊕ Bool)) ℤ :=
  (Sum.elim (fun b => if b then (Sum.elim (Sum.elim (fun _ => -1)
    (fun _ => -1))
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 0))) else (Sum.elim (Sum.elim (fun _ => 0)
    (fun _ => 0))
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 1))))
    (Sum.elim (fun b => if b then (Sum.elim (Sum.elim (fun _ => 1)
    (fun _ => 0))
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 0))) else (Sum.elim (Sum.elim (fun _ => 0)
    (fun _ => 0))
    (Sum.elim (fun _ => 0)
    (fun b => if b then 1 else 0))))
    (fun b => if b then (Sum.elim (Sum.elim (fun _ => 0)
    (fun _ => 1))
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 0))) else (Sum.elim (Sum.elim (fun _ => 0)
    (fun _ => 0))
    (Sum.elim (fun _ => 1)
    (fun b => if b then 0 else 0))))))

private def rowsB : Matrix (Unit ⊕ (Unit ⊕ Unit)) (Unit ⊕ (Unit ⊕ Unit)) ℤ :=
  (Sum.elim (fun _ => (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 1)
    (fun _ => 0))))
    (Sum.elim (fun _ => (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 1)
    (fun _ => 1))))
    (fun _ => (Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 1)
    (fun _ => 0))))))

private def invB : Matrix (Unit ⊕ (Unit ⊕ Unit)) (Unit ⊕ (Unit ⊕ Unit)) ℤ :=
  (Sum.elim (fun _ => (Sum.elim (fun _ => -1)
    (Sum.elim (fun _ => 0)
    (fun _ => 1))))
    (Sum.elim (fun _ => (Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 0)
    (fun _ => 0))))
    (fun _ => (Sum.elim (fun _ => -1)
    (Sum.elim (fun _ => 1)
    (fun _ => 0))))))

private def colsB : Matrix (Bool ⊕ (Bool ⊕ Bool)) (Unit ⊕ (Unit ⊕ Bool)) ℤ :=
  (Sum.elim (fun b => if b then (Sum.elim (fun _ => -1)
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 0))) else (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 1))))
    (Sum.elim (fun b => if b then (Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 0))) else (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0)
    (fun b => if b then 1 else 0))))
    (fun b => if b then (Sum.elim (fun _ => -1)
    (Sum.elim (fun _ => 0)
    (fun b => if b then 0 else 0))) else (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 1)
    (fun b => if b then 0 else 0))))))

private def topA : Matrix (Unit ⊕ Unit) (Unit ⊕ Bool) ℤ :=
  (Sum.elim (fun _ => (Sum.elim (fun _ => 0)
    (fun b => if b then 1 else 0)))
    (fun _ => (Sum.elim (fun _ => 1)
    (fun b => if b then 0 else 0))))

private def topB : Matrix Unit (Unit ⊕ Bool) ℤ :=
  (fun _ => (Sum.elim (fun _ => 0)
    (fun b => if b then 1 else 0)))

variable {Z : v359527} {x y z u : Mark} {s : ℝ} (h : Tripod Z x y z u s)
  (p : Nat.Primes)

private theorem okPair (hx : x.v818032) (hu : u.v818032) (t : ℝ) :
    Good (v908891 x u t) := by
  refine ⟨?_,fun _ => ⟨false, fun _ => by simp [v908891]⟩⟩
  rintro (_|_)
  · exact hx
  · exact hu

include h

private theorem okSrc (t : ℝ) : Good (src x y z u t) :=
  (okPair h.ax h.au t).v078602 ((okPair h.ay h.au t).v078602 (okPair h.az h.au t))

private theorem three (t : ℝ) :
    Z.Δ p.val (src x y z u t) = 3*(t+call s t) := by
  have f := (Z.model.w025881 p.2).w727006
  unfold src
  rw [f.add _ _ (okPair h.ax h.au t) ((okPair h.ay h.au t).v078602 (okPair h.az h.au t)),
    f.add _ _ (okPair h.ay h.au t) (okPair h.az h.au t), pair Z p h.ax h.au,
    pair Z p h.ay h.au, pair Z p h.az h.au, h.xu, h.yu, h.zu]
  ring

theorem lineBound (t : ℝ) :
    2*t + Z.Δ p.val (line x y z 1 0) ≤ 3*(t + call s t) := by
  have a : Good (twins u t) := w120854 (fun _ => h.au) _
  have b := goodLine h 1 0
  have ab : Good ((twins u t).v108763 topA (line x y z 1 0)) := by
    refine a.v108763 b.1 ?_
    refine fun _ => ⟨.inr false,fun _ => by simp [line],?_⟩
    rintro (_|_) <;> rfl
  have f := (Z.model.w025881 p.2).w727006
  have up := f.w881442 _ _ _ a b ab
  rw [f.add _ _ a b] at up
  have l : rowsA * invA = 1 := by
    apply Matrix.ext
    rintro ((_|_)|_) ((_|_)|_) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique] <;>
      simp [rowsA, invA]
  have r : invA * rowsA = 1 := by
    apply Matrix.ext
    rintro (_|(_|_)) (_|(_|_)) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique] <;>
      simp [rowsA, invA]
  have step := f.mono _ _ rowsA invA colsA (okSrc h t) ab l r
    (by
      apply Matrix.ext
      rintro ((_|_)|_) ((_|_)|(_|(_|_))) <;>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool] <;>
        simp [src, rowsA, colsA, topA, twins, line, v078602, v108763, v908891,
          v930599, Matrix.fromBlocks])
    (by
      rintro ((_|_)|((_|_)|(_|_))) ((_|_)|(_|(_|_))) <;>
        simp [colsA, src, twins, line, v078602, v108763, v908891, v930599])
  have both := up.trans step
  rw [three h p, show Z.Δ p.val (twins u t) = 2*t by
    unfold twins
    rw [f.diag _ _ (fun _ => h.au)]
    simp [two_mul]] at both
  exact both

theorem planeBound (t : ℝ) :
    t + Z.Δ p.val (plane x y z 1 0) ≤ 3*(t + call s t) := by
  have a := goodSingle h.au t
  have b := goodPlane h 1 0
  have ab : Good ((single u t).v108763 topB (plane x y z 1 0)) := by
    refine a.v108763 b.1 ?_
    rintro (_|_)
    · refine ⟨.inl (),?_,fun _ => rfl⟩
      rintro (_|_) <;> simp [plane,single,v108763,v930599,Matrix.fromBlocks]
    · refine ⟨.inr false,?_,fun _ => rfl⟩
      rintro (_|_) <;> simp [plane,v108763,v224196,Matrix.fromBlocks]
  have f := (Z.model.w025881 p.2).w727006
  have up := f.w881442 _ _ _ a b ab
  rw [f.add _ _ a b] at up
  have l : rowsB * invB = 1 := by
    apply Matrix.ext
    rintro (_|(_|_)) (_|(_|_)) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique] <;>
      simp [rowsB, invB]
  have r : invB * rowsB = 1 := by
    apply Matrix.ext
    rintro (_|(_|_)) (_|(_|_)) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique] <;>
      simp [rowsB, invB]
  have step := f.mono _ _ rowsB invB colsB (okSrc h t) ab l r
    (by
      apply Matrix.ext
      rintro (_|(_|_)) (_|(_|(_|_))) <;>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool] <;>
        simp [src, rowsB, colsB, topB, single, plane, v224196, v078602, v108763, v908891,
          v930599, Matrix.fromBlocks])
    (by
      rintro ((_|_)|((_|_)|(_|_))) (_|(_|(_|_))) <;>
        simp [colsB, src, single, plane, v224196, v078602, v108763, v908891, v930599])
  have both := up.trans step
  rw [three h p, show Z.Δ p.val (single u t) = t by
    unfold single
    rw [f.diag _ _ (fun _ => h.au)]
    simp] at both
  exact both

theorem center : 26*s/125 ≤ score Z p x y z 1 0 := by
  let t := 2*s/5
  have rev := reverseCall Z p h.ax h.au t
  rw [h.xu] at rev
  have b := planeBound h p (-t)
  rw [← rev] at b
  rw [expanded h p (by decide : (1:ℕ) ≠ 0)]
  simp only [nu, Nat.cast_one, padicValInt.one, Nat.cast_zero, sub_zero]
  have a := lineBound h p t
  dsimp [t] at a b
  linarith only [normalGap h.pos.le, a, b]

end BranchContact
#print axioms BranchContact.lineBound
#print axioms BranchContact.planeBound
#print axioms BranchContact.center
