import Coins
import MixedPrice

/-! Local coordinate changes on the image lattices of the released tests. -/
noncomputable section
open w357961 v747052.Sub v556251
namespace BranchContact
abbrev Mark := ClockWitness.Label
abbrev Test (ι κ : Type) := w911996 v642603 ι κ
abbrev Good {ι κ : Type} [DecidableEq ι] (s : Test ι κ) := s.v225906 w142571.v818032
abbrev nu (p : Nat.Primes) (n : ℕ) : ℝ := padicValInt p.val (n : ℤ)

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
  {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)

def imageOf (s : Test ι κ) : D.R.T.Sub ι :=
  v814383 s.v fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))

omit [DecidableEq ι] in
theorem image_mem {s : Test ι κ} [DecidableEq ι] (hs : Good s) :
    imageOf D s ∈ D.R.T.L ι :=
  D.R.T.tow738040.w119062 (w521115.w191138 hs.2)
    fun i => w366062 _ (D.R.w213857 (hs.1 i))

omit [DecidableEq ι] in
private theorem image_scale {x : Mark} (hx : x.v818032) (a : ℝ) (n : ℕ) (hn : n ≠ 0)
    (z : ι → ℤ) :
    v345744 (fun j => (n:ℤ) * z j) (D.R.T.w857491 (-a) (D.R.U x)) =
    v345744 z (D.R.T.w857491 (-(a-nu p n)) (D.R.U x)) := by
  have hs := D.R.mem x hx
  have h : Matrix.of (fun j (_ : Unit) => (n:ℤ)*z j) =
      Matrix.of (fun j (_ : Unit) => z j) * ((n:ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext j k
    cases k
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, mul_comm]
  unfold v345744
  rw [h, ← v708928, ← w956639 _ _ hs, D.w391798 p.2 _ hs (n:ℤ) (by exact_mod_cast hn),
    ← w571527 _ _ hs]
  rw [show -a + (padicValInt p.val (n:ℤ) : ℝ) = -(a-nu p n) by unfold nu; ring]

omit [DecidableEq ι] in
theorem transport {s r : Test ι κ} (hs : ∀ i, (s.x i).v818032)
    (P : Matrix ι ι ℤ) (c : κ → ℕ) (hc : ∀ i, c i ≠ 0)
    (mat : ∀ j i, (P * s.v) j i = (c i : ℤ) * r.v j i)
    (tags : ∀ i, r.x i = s.x i) (weights : ∀ i, r.β i = s.β i - nu p (c i)) :
    (imageOf D s).map P = imageOf D r := by
  unfold imageOf
  rw [v042817]
  unfold v814383
  refine Finset.sup_congr rfl ?_
  intro i _
  simp only [mat, tags, weights]
  exact image_scale D (hs i) _ _ (hc i) _

private theorem cancel {P Q : Matrix ι ι ℤ} {n : ℕ} (hn : n ≠ 0) (h : Q*P = (n:ℤ) • 1)
    {S T : D.R.T.Sub ι} (hS : S ∈ D.R.T.L ι) (hT : T ∈ D.R.T.L ι) :
    D.R.T.rel (S.map P) (T.map P) = D.R.T.rel S T := by
  have hs := D.R.T.w455080 ι hS
  have ht := D.R.T.w455080 ι hT
  have step := D.R.T.w112482 Q (S.map P) (T.map P)
  rw [v708928, v708928, h, D.w391798 p.2 _ hs _ (by exact_mod_cast hn),
    D.w391798 p.2 _ ht _ (by exact_mod_cast hn), w530617 _ hs ht] at step
  exact le_antisymm (D.R.T.w112482 P S T) step

/-- A nonsingular output map preserves the difference of prices. Its inverse
need only exist after multiplication by a nonzero integer. -/
theorem compare {s s' : Test ι κ} {r r' : Test ι τ}
    (hs : Good s) (hs' : Good s') (hr : Good r) (hr' : Good r')
    {P Q : Matrix ι ι ℤ} {n : ℕ} (hn : n ≠ 0) (h : Q*P = (n:ℤ) • 1)
    (push : (imageOf D s).map P = imageOf D s')
    (ref : (imageOf D r).map P = imageOf D r') :
    Z.Δ p.val s' - Z.Δ p.val r' = Z.Δ p.val s - Z.Δ p.val r := by
  have signed {a : Test ι κ} {b : Test ι τ} (ha : Good a) (hb : Good b) :
      Z.Δ p.val a - Z.Δ p.val b =
      (D.R.T.rel (imageOf D a) (imageOf D b)).toReal -
      (D.R.T.rel (imageOf D b) (imageOf D a)).toReal := by
    rw [← D.R.value a ha, ← D.R.value b hb]
    exact w738040.w585891 (N := D.R.T.tow738040) (ι := ι)
      ⟨_,image_mem D ha⟩ ⟨_,image_mem D hb⟩
  rw [signed hs' hr', signed hs hr, ← push, ← ref,
    cancel D hn h (image_mem D hs) (image_mem D hr),
    cancel D hn h (image_mem D hr) (image_mem D hs)]

end BranchContact
#print axioms BranchContact.transport
#print axioms BranchContact.compare
