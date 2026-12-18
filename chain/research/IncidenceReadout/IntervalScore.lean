import Images
import Gap
import Recovery

noncomputable section
open w357961 w357961.v747052.Sub w357961.w911996 BranchContact ClockWitness
namespace Incidence

variable {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)

theorem scoreIsDefect {x y z u : Mark} {s : ℝ} (h : Tripod Z x y z u s) (n : ℕ) (k : ℝ) :
    score Z p x y z n k = defect D.R.T.tow924590 (n:ℤ)
      (piece D z 0) (piece D x k) (piece D y k) := by
  have hb : base (piece D z 0) (piece D x k) ∈ D.R.T.L R := by
    rw [base, ← axesImage]
    exact image_mem D ((goodSingle h.az 0).v078602 (goodSingle h.ax k))
  have ht : tilted (n:ℤ) (piece D z 0) (piece D x k) (piece D y k) ∈ D.R.T.L R := by
    rw [tilted, base, ← planeImage]
    exact image_mem D (goodPlane h n k)
  have price {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {a : Test ι κ} (ha : Good a) :
      Z.Δ p.val a = D.R.T.w907786 (imageOf D a) := (D.R.value _ ha).symm
  rw [oneInterval D.R.T.tow738040 (n:ℤ) (pieceMem D h.az 0) (pieceMem D h.ax k)
      (pieceMem D h.ay k) hb ht (axesValue D h.az h.ax k), score,
    price (w372783 h.ax h.ay k k), price (MixedPrice.valid h.az h.ay n k),
    price (MixedPrice.valid h.az h.ax n k), price (goodLine h n k), price (goodPlane h n k),
    pairImage, mixedImage, mixedImage, lineImage, planeImage]
  rfl

theorem nonnegative (W : v359527) (q : Nat.Primes) {x y z u : Mark}
    {s : ℝ} (h : Tripod W x y z u s) (n : ℕ) (k : ℝ) : 0 ≤ score W q x y z n k := by
  obtain ⟨T⟩ := W.w391324 q.2
  rw [scoreIsDefect T h]
  exact ENNReal.toReal_nonneg

abbrev Space := D.R.T.Sub R
abbrev horizon : Space D := axis D.R.T.tov747052
abbrev direction (a : ℤ) : Space D := graph D.R.T.tov747052 a
abbrev size (S T : Space D) := (D.R.T.rel S T).toReal

def observe (A B : Space D) (k : ℝ) :=
  reading (size D) (horizon D) A B
    (col (piece D coinX k)) (col (piece D coinY k)) (row (piece D coinZ 0))

theorem oriented {a b : ℤ} (hab : a ≤ b) (k : ℝ) :
    observe D (direction D a) (direction D b) k =
      score Z p coinX coinY coinZ (b-a).natAbs k := by
  rw [observe, evaluated, scoreIsDefect D (coins Z)]
  have e : ((b-a).natAbs : ℤ) = b-a := by omega
  rw [e]

theorem coordinateFormula (a b : ℤ) (k : ℝ) :
    observe D (direction D a) (direction D b) k =
      score Z p coinX coinY coinZ (b-a).natAbs k := by
  rcases le_total a b with hab|hba
  · exact oriented D hab k
  · rw [show (b-a).natAbs = (a-b).natAbs by omega, ← oriented D hba k]
    exact symmetric _ _ _ _ _ _ _

theorem readHeight {a b : ℤ} (hne : a ≠ b) (k : ℕ) {w : ℝ}
    (hw : |w - observe D (direction D a) (direction D b) k| ≤ 1/400) :
    77/10000 < w ↔ k = (b-a).natAbs.factorization p.val := by
  rw [coordinateFormula] at hw
  exact read (coins Z) p (by omega : (b-a).natAbs ≠ 0) hw

end Incidence
#print axioms Incidence.scoreIsDefect
#print axioms Incidence.nonnegative
#print axioms Incidence.coordinateFormula
#print axioms Incidence.readHeight
