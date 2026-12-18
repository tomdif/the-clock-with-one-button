import Readings
open w357961 w357961.w911996 ClockWitness v747052.Sub

noncomputable section
namespace BranchContact

private def scaleDiag (a b : ℕ) : Matrix R R ℤ := fun i j => match i,j with
  | .inl _, .inl _ => a
  | .inr _, .inr _ => b
  | _,_ => 0

private def ref (z : Mark) (d : ℝ) : Test R R :=
  v930599 (fun _ => z) (Sum.elim (fun _ => 0) (fun _ => d))

private theorem refprice (Z : v359527) (p : Nat.Primes) {z : Mark} (hz : z.v818032) (d : ℝ) :
    Z.Δ p.val (ref z d) = d := by
  unfold ref
  rw [(Z.model.w025881 p.2).w727006.diag _ _ (fun _ => hz)]
  simp [Fintype.sum_sum_type]

private def factors {α : Type} (n : ℕ) : Unit ⊕ α → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => n)

private theorem nz {n : ℕ} (hn : n ≠ 0) {α : Type} : ∀ i : Unit ⊕ α, factors n i ≠ 0 := by
  rintro (_|_) <;> simp [factors,hn]

variable {Z : v359527} {x y z u : Mark} {s : ℝ} (h : Tripod Z x y z u s)
  (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0)
include h hn

theorem lineShift (k : ℝ) :
    Z.Δ p.val (line x y z n k) = Z.Δ p.val (line x y z 1 (k-nu p n)) := by
  obtain ⟨D⟩ := Z.w391324 p.2
  have m := transport D (r := line x y z 1 (k-nu p n)) (goodLine h n k).1 1
    (factors n) (nz hn) (by
      intro j i
      rw [Matrix.one_mul]
      cases i <;> simp [line, factors])
    (fun _ => rfl) (by rintro (_|_) <;> simp [line, factors, nu])
  rw [v117787] at m
  rw [← D.R.value _ (goodLine h n k), ← D.R.value _ (goodLine h 1 (k-nu p n))]
  exact congrArg D.R.T.w907786 m

theorem planeShift (k : ℝ) :
    Z.Δ p.val (plane x y z n k) = Z.Δ p.val (plane x y z 1 (k-nu p n)) + nu p n := by
  obtain ⟨D⟩ := Z.w391324 p.2
  have inv : scaleDiag n 1 * scaleDiag 1 n = (n:ℤ) • 1 := by
    ext (i|i) (j|j) <;> simp [scaleDiag, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.smul_apply]
  have mov := transport D (r := plane x y z 1 (k-nu p n)) (goodPlane h n k).1
    (scaleDiag 1 n) (factors n) (nz hn) (by
      rintro (_|_) (_|b) <;> try cases b
      all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, plane, single, scaleDiag, factors,
        v108763, v930599, v224196, Matrix.fromBlocks])
    (fun _ => rfl) (by rintro (_|b) <;> try cases b
                       all_goals simp [plane, single, factors, nu, v108763, v930599, v224196])
  have ok (d : ℝ) : Good (ref z d) := w120854 (fun _ => h.az) _
  have base := transport D (r := ref z (-nu p n)) (ok 0).1 (scaleDiag 1 n)
    (factors n) (nz hn) (by
      rintro (_|_) (_|_) <;> simp [ref,v930599,scaleDiag,factors])
    (fun _ => rfl) (by rintro (_|_) <;> simp [ref,v930599,factors,nu])
  have v := compare D (goodPlane h n k) (goodPlane h 1 (k-nu p n))
    (ok 0) (ok (-nu p n)) hn inv mov base
  rw [refprice Z p h.az, refprice Z p h.az] at v
  linarith

/-- The full graph translates, even when its two three-input prices are unknown. -/
theorem translation (k : ℝ) :
    score Z p x y z n k = score Z p x y z 1 (k-nu p n) := by
  rw [expanded h p hn, expanded h p (by decide : (1:ℕ) ≠ 0), lineShift h p hn, planeShift h p hn]
  simp only [nu, Nat.cast_one, padicValInt.one, Nat.cast_zero, sub_zero]
  ring

end BranchContact
#print axioms BranchContact.lineShift
#print axioms BranchContact.planeShift
#print axioms BranchContact.translation
