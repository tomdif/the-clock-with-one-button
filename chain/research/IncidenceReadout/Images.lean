import GraphCut
import Scale

/-! Match the actual tested matrices with subobjects in the local geometry. -/
open w357961 w357961.w911996 v747052.Sub v556251 BranchContact ClockWitness
noncomputable section
namespace Incidence

variable {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)

def piece (x : Mark) (k : ℝ) := D.R.T.w857491 (-k) (D.R.U x)

theorem pieceMem {x : Mark} (hx : x.v818032) (k : ℝ) : piece D x k ∈ D.R.T.L Unit :=
  w366062 _ (D.R.w213857 hx)

theorem onePiece (x : Mark) (k : ℝ) :
    imageOf D (single x k) = piece D x k := w713425 _

theorem oneValue {x : Mark} (hx : x.v818032) (k : ℝ) :
    D.R.T.w907786 (piece D x k) = k := by
  rw [← onePiece, imageOf,D.R.value _ (goodSingle hx k)]
  unfold single
  rw [(Z.model.w025881 p.2).w727006.diag _ _ (fun _ => hx)]
  simp

theorem pairImage (x y : Mark) (k : ℝ) :
    imageOf D (v224196 x k y k) = piece D x k ⊔ piece D y k := by
  rw [imageOf,w824857]
  simp only [v224196,Matrix.of_apply,Bool.false_eq_true,↓reduceIte,w872269]
  rfl

theorem mixedImage (z y : Mark) (n : ℕ) (k : ℝ) :
    imageOf D (MixedPrice.test z y n k) = imageJoin (n:ℤ) (piece D z 0) (piece D y k) := by
  rw [imageOf,w824857]
  simp only [MixedPrice.test,Bool.false_eq_true,↓reduceIte,w872269]
  rfl

theorem lineImage (x y z : Mark) (n : ℕ) (k : ℝ) :
    imageOf D (line x y z n k) = imageJoin (n:ℤ) (piece D z 0) (piece D x k) ⊔
      imageJoin (n:ℤ) (piece D z 0) (piece D y k) := by
  rw [imageOf, v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  simp only [line,show (Finset.univ : Finset Unit) = {()} by decide,Fintype.univ_bool,
    Finset.sup_insert,Finset.sup_singleton,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,↓reduceIte,w872269,imageJoin,piece,times]
  ac_rfl

theorem planeImage (x y z : Mark) (n : ℕ) (k : ℝ) :
    imageOf D (plane x y z n k) = row (piece D z 0) ⊔ col (piece D x k) ⊔
      slant (n:ℤ) (piece D y k) := by
  rw [imageOf, v814383, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  simp only [plane, single, v108763, v930599, v224196,
    show (Finset.univ : Finset Unit) = {()} by decide,Fintype.univ_bool,Finset.sup_insert,Finset.sup_singleton,
    Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,↓reduceIte, row,col,slant,piece]
  rw [sup_assoc]
  congr 1
  · congr 1
    funext i
    rcases i with _|_ <;> simp [Matrix.fromBlocks]
  · rw [sup_comm]
    congr 1 <;> congr 1 <;>
      funext i <;> rcases i with _|_ <;> simp [Matrix.fromBlocks]

def axesTest (z x : Mark) (k : ℝ) := (single z 0).v078602 (single x k)

theorem axesImage (z x : Mark) (k : ℝ) :
    imageOf D (axesTest z x k) = row (piece D z 0) ⊔ col (piece D x k) := by
  rw [imageOf,v814383,← Finset.univ_disjSum_univ,Finset.sup_disjSum]
  simp only [axesTest,single,v078602,v108763,v930599,
    show (Finset.univ : Finset Unit) = {()} by decide,Finset.sup_singleton,Sum.elim_inl,Sum.elim_inr,row,col,piece]
  congr 1 <;> congr 1 <;>
    funext i <;> rcases i with _|_ <;> simp [Matrix.fromBlocks]

theorem axesValue {x z : Mark} (hz : z.v818032) (hx : x.v818032) (k : ℝ) :
    D.R.T.w907786 (row (piece D z 0) ⊔ col (piece D x k)) =
      D.R.T.w907786 (piece D z 0) + D.R.T.w907786 (piece D x k) := by
  have f := (Z.model.w025881 p.2).w727006
  have ok := (goodSingle hz 0).v078602 (goodSingle hx k)
  rw [← axesImage, imageOf, axesTest, D.R.value _ ok, f.add _ _ (goodSingle hz 0) (goodSingle hx k),
    ← onePiece, ← onePiece D x, imageOf, imageOf, D.R.value _ (goodSingle hz 0),
    D.R.value _ (goodSingle hx k)]

end Incidence
#print axioms Incidence.planeImage
#print axioms Incidence.axesValue
