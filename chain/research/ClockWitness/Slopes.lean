import MixedPrice
import Coins

/-! Two slopes a < a + n. The arithmetic shift measures their order of contact. -/
open w357961
noncomputable section
namespace ClockWitness.Slopes
abbrev Rows := Unit ⊕ Unit
abbrev Cols := Bool ⊕ Bool

/-- Interleaved columns e₁, (1,a), e₂, (1,a+n). -/
def lines (x y : Label) (a : ℤ) (n : ℕ) (t : ℝ) : w911996 v642603 Rows Cols :=
  ⟨fun i j => match i,j with
    | .inl _, .inl _ => 1
    | .inl _, .inr b => if b then 1 else 0
    | .inr _, .inl b => if b then a else 0
    | .inr _, .inr b => if b then a+n else 1,
    Sum.elim (fun b => if b then y else x) (fun b => if b then y else x),
    Sum.elim (fun b => if b then t else 0) (fun b => if b then t else 0)⟩

private def block (x y : Label) (n : ℕ) (t : ℝ) :=
  (MixedPrice.test x y 1 t).v078602 (MixedPrice.test x y n t)

private def P (a : ℤ) : Matrix Rows Rows ℤ := fun i j => match i,j with
  | .inl _, .inl _ => 1
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => a
  | .inr _, .inr _ => 1

private def Q (a b : ℤ) : Matrix Cols Cols ℤ := fun i j => match i,j with
  | .inl i, .inl j | .inr i, .inr j => if i = j then 1 else 0
  | .inl i, .inr j => if i && j then b else 0
  | .inr i, .inl j => if !i && !j then -a else 0

private theorem inverse (a : ℤ) : P a * P (-a) = 1 := by
  ext (i|i) (j|j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, P]

private theorem forward (x y : Label) (a : ℤ) (n : ℕ) (t : ℝ) :
    (lines x y a n t).v = P a * (block x y n t).v * Q a 1 := by
  ext (i|i) (j|j) <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique] <;>
    simp [P, Q, block, lines,
      w911996.v078602, w911996.v108763, MixedPrice.test, Matrix.fromBlocks]

private theorem backward (x y : Label) (a : ℤ) (n : ℕ) (t : ℝ) :
    (block x y n t).v = P (-a) * (lines x y a n t).v * Q (-a) (-1) := by
  ext (i|i) (j|j) <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique] <;>
    simp [P, Q, block, lines,
      w911996.v078602, w911996.v108763, MixedPrice.test, Matrix.fromBlocks]

private theorem compatible (x y : Label) (a b : ℤ) (n : ℕ) (t : ℝ) :
    ∀ i j, Q a b i j ≠ 0 → (block x y n t).x i = (block x y n t).x j ∧
      (block x y n t).β j ≤ (block x y n t).β i := by
  rintro (i|i) (j|j) <;> cases i <;> cases j <;>
    simp [block, w911996.v078602, w911996.v108763, MixedPrice.test, Q]

theorem split {f : w473935 v642603} (hf : v602443 w142571.v818032 f)
    {x y : Label} (hx : x.v818032) (hy : y.v818032) (a : ℤ) (n : ℕ) (t : ℝ) :
    f (lines x y a n t) = f (MixedPrice.test x y 1 t) + f (MixedPrice.test x y n t) := by
  have hL : (lines x y a n t).v225906 w142571.v818032 := by
    constructor
    · rintro (i|i) <;> cases i <;> first | exact hx | exact hy
    · rintro (i|i)
      · refine ⟨.inl false, ?_⟩
        rintro (j|j) <;> simp [lines]
      · refine ⟨.inr false, ?_⟩
        rintro (j|j) <;> simp [lines]
  have hB : (block x y n t).v225906 w142571.v818032 := by
    constructor
    · exact hL.1
    · rintro (i|i)
      · refine ⟨.inl false, ?_⟩
        rintro (j|j) <;> simp [block, w911996.v078602, w911996.v108763, MixedPrice.test, Matrix.fromBlocks]
      · refine ⟨.inr false, ?_⟩
        rintro (j|j) <;> simp [block, w911996.v078602, w911996.v108763, MixedPrice.test, Matrix.fromBlocks]
  have rev : P (-a) * P a = 1 := by simpa using inverse (-a)
  rw [← hf.add _ _ (MixedPrice.valid hx hy 1 t) (MixedPrice.valid hx hy n t)]
  exact le_antisymm
    (hf.mono _ _ _ _ _ hB hL (inverse a) rev (forward x y a n t) (compatible x y a 1 n t))
    (hf.mono _ _ _ _ _ hL hB rev (inverse a) (backward x y a n t) (compatible x y (-a) (-1) n t))

def response (d t : ℝ) := t + call d t

theorem contact (Z : v359527) (p : Nat.Primes) {x y : Label}
    (hx : x.v818032) (hy : y.v818032) (a : ℤ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    let d := dist (Z.F x) (Z.F y)
    let v : ℝ := padicValInt p.val (n : ℤ)
    Z.J (lines x y a n t) = 2 * response d t ∧
    Z.Δ p.val (lines x y a n t) = response d t + response d (t-v) := by
  dsimp only
  rw [split Z.model.v586620.w727006 hx hy,
    split (Z.model.w025881 p.2).w727006 hx hy,
    MixedPrice.global_eq Z hx hy (by decide : (1:ℕ) ≠ 0),
    MixedPrice.global_eq Z hx hy hn,
    MixedPrice.shift Z hx hy p (by decide : (1:ℕ) ≠ 0),
    MixedPrice.shift Z hx hy p hn, Nat.cast_one, padicValInt.one, Nat.cast_zero, sub_zero,
    w083745.w773961 Z hx hy, w083745.w773961 Z hx hy]
  rw [two_mul]
  exact ⟨rfl,rfl⟩

private theorem simple (t : ℝ) : response 0 t = max t 0 := by
  simp [response, call]
  simp only [max_def]
  split_ifs <;> linarith

/-- At one common mark the price drop is exactly contact, capped by resolution. -/
theorem depth (Z : v359527) (p : Nat.Primes) {x : Label}
    (hx : x.v818032) (a : ℤ) {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Z.J (lines x x a n t) - Z.Δ p.val (lines x x a n t) =
      min t (padicValInt p.val (n : ℤ) : ℝ) := by
  obtain ⟨g,l⟩ := contact Z p hx hx a hn t
  rw [g,l,dist_self,simple,simple,max_eq_left ht]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- One and the same developed object carries both phenomena. -/
theorem together (m : v827334) :
    ∃ Z : v359527,
      Tripod Z (tag (Coins.obs Coins.first)) (tag (Coins.obs Coins.second))
        (tag (Coins.obs Coins.parity)) (middle (Coins.obs Coins.both)) Coins.span ∧
      ∀ (p : Nat.Primes) (x : Label), x.v818032 → ∀ (a : ℤ) (n : ℕ), n ≠ 0 →
        ∀ t : ℝ, 0 ≤ t → Z.J (lines x x a n t) - Z.Δ p.val (lines x x a n t) =
          min t (padicValInt p.val (n : ℤ) : ℝ) := by
  obtain ⟨Z,_⟩ := MixedPrice.from_input m
  exact ⟨Z, Coins.coinTripod Z, fun p _ hx a _ hn _ ht => depth Z p hx a hn ht⟩

end ClockWitness.Slopes

#print axioms ClockWitness.Slopes.split
#print axioms ClockWitness.Slopes.contact
#print axioms ClockWitness.Slopes.depth
#print axioms ClockWitness.Slopes.together
