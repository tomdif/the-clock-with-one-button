import Flux

/-! A uniform bound for the variation on at least one of many narrow bands. -/
noncomputable section
open Finset
namespace Motion

variable {X : Type*} [MetricSpace X]

theorem thin_band (S : Finset X) (a : X) (b : ℝ) {δ : ℝ} (hd : 0 < δ)
    {B m : ℕ} (hm : 0 < m) (size : S.card ≤ m*B) :
    ∃ c : ℝ, b ≤ c ∧ c ≤ b + 3*δ*m ∧
      ∃ V : Finset X, V.card ≤ B ∧ ∀ z, z ∈ V ↔ z ∈ S ∧ |dist z a - c| ≤ δ := by
  classical
  let c := fun i : ℕ => b+3*δ*i
  let U := fun i => S.filter (fun z => |dist z a - c i| ≤ δ)
  have apart (i j : ℕ) (lt : i < j) (z : X) (hi : z ∈ U i) (hj : z ∈ U j) : False := by
    have e : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
    have l := (abs_le.mp (mem_filter.mp hi).2).2
    have r := (abs_le.mp (mem_filter.mp hj).2).1
    unfold c at l r
    linarith [mul_le_mul_of_nonneg_left e hd.le]
  have ds : (↑(range m) : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne ne with l|l
    · exact apart _ _ l z hi hj
    exact apart _ _ l z hj hi
  have bound : ∑ i ∈ range m, (U i).card ≤ m*B := by
    rw [← card_biUnion ds]
    exact (card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)).trans size
  have pick : ∃ i ∈ range m, (U i).card ≤ B := by
    by_contra! bad
    have lo : ∑ _i ∈ range m, B < ∑ i ∈ range m, (U i).card :=
      sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hm⟩ bad
    exact bound.not_gt (by simpa using lo)
  obtain ⟨i,hi,small⟩ := pick
  refine ⟨c i,le_add_of_nonneg_right (by positivity),?_,U i,small,fun _ => mem_filter⟩
  have le : (i:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
  exact add_le_add_right (mul_le_mul_of_nonneg_left le (by positivity)) _

def unitSq := Set.Icc (0:ℝ) 1

def Sheet (W : ℝ → ℝ → X) : Prop :=
  ∀ s ∈ unitSq, ∀ t ∈ unitSq, ∀ u ∈ unitSq, ∀ v ∈ unitSq,
    dist (W s u) (W t v) ≤ |s-t|+|u-v|

lemma grid_mem {n : ℕ} (hn : 0 < n) {i : ℕ} (le : i ≤ n) : (i:ℝ)/n ∈ unitSq :=
  ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast le)⟩

lemma grid_adj (n : ℕ) {i k : ℕ} (a : i ≤ k+1) (b : k ≤ i+1) :
    |(i:ℝ)/n - (k:ℝ)/n| ≤ 1/(n:ℝ) := by
  rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  have l : (i:ℝ) ≤ k+1 := by exact_mod_cast a
  have r : (k:ℝ) ≤ i+1 := by exact_mod_cast b
  constructor <;> linarith [l,r]
/-- For every pair of positive mesh parameters, one band carries a short
chain crossing the square. The variation bound is independent of m. -/
theorem select_chain {W : ℝ → ℝ → X} (hw : Sheet W) (a : X)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {b η : ℝ} (room : 6 < η*k)
    (left : ∀ u ∈ unitSq, dist (W 0 u) a < b)
    (right : ∀ u ∈ unitSq, b+η ≤ dist (W 1 u) a) :
    let δ := 2/((k*m:ℕ):ℝ)
    ∃ (c : ℝ) (r : ℕ) (p : ℕ → X), b ≤ c ∧ c ≤ b+η ∧ r*δ ≤ 8*(k:ℝ) ∧
      (∃ s ∈ unitSq, W s 0 = p 0) ∧ (∃ s ∈ unitSq, W s 1 = p r) ∧
      (∀ i, ∃ s ∈ unitSq, ∃ u ∈ unitSq, W s u = p i) ∧
      (∀ i, |dist (p i) a - c| ≤ δ) ∧ (∀ i, dist (p i) (p (i+1)) ≤ δ) := by
  classical
  let n := k*m
  have hn : 0 < n := by unfold n; positivity
  let d := 2/(n:ℝ)
  have hd : 0 < d := by unfold d; positivity
  let G := fun i j : ℕ => W ((i:ℝ)/n) ((j:ℝ)/n)
  let S := ((range (n+1)) ×ˢ range (n+1)).image (fun q => G q.1 q.2)
  have size : S.card ≤ m*(4*k*n) := by
    apply card_image_le.trans
    rw [card_product,card_range]
    calc
      _ ≤ (2*n)*(2*n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by unfold n; ring
  obtain ⟨c,lo,up,V,small,mem⟩ := thin_band S a b hd hm size
  have cw : c ≤ b+η := by
    have e : 3*d*m ≤ η := by
      unfold d
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      unfold n
      rw [Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_right room.le (show (0:ℝ) ≤ m by positivity)]
    exact up.trans (by linarith)
  let P := fun x => ∃ s ∈ unitSq, W s 0 = x
  have near : ∀ i j l t : ℕ, i ≤ n → j ≤ n → l ≤ n → t ≤ n →
      i ≤ l+1 → l ≤ i+1 → j ≤ t+1 → t ≤ j+1 → dist (G i j) (G l t) ≤ d := by
    intro i j l t hi hj hl ht u v w z
    apply (hw _ (grid_mem hn hi) _ (grid_mem hn hl) _ (grid_mem hn hj) _ (grid_mem hn ht)).trans
    have e := add_le_add (grid_adj n u v) (grid_adj n w z)
    exact e.trans (by unfold d; rw [← add_div]; norm_num)
  have l (i : ℕ) (hi : i ≤ n) : dist (G 0 i) a < c := by
    simpa [G] using (left _ (grid_mem hn hi)).trans_le lo
  have endG (i : ℕ) : G i n = W ((i:ℝ)/n) 1 := by simp [G, hn.ne']
  have r (i : ℕ) (hi : i ≤ n) : c ≤ dist (G n i) a := by
    simpa [G,hn.ne'] using cw.trans (right _ (grid_mem hn hi))
  have band (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (hit : |dist (G i j) a - c| ≤ d) :
      G i j ∈ V := (mem _).mpr ⟨mem_image.mpr ⟨(i,j), mem_product.mpr
        ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩,rfl⟩,hit⟩
  have bot (i : ℕ) (hi : i ≤ n) : P (G i 0) := ⟨_,grid_mem hn hi,by simp [G]⟩
  obtain ⟨t,ht,i,hi,p,first,last,inV,walk⟩ := crossing hd.le a G V P near l r band bot
  refine ⟨c,t,p,lo,cw,?_,first,⟨_,grid_mem hn hi, (endG i).symm.trans last.symm⟩,?_,
    fun j => ((mem _).mp (inV j)).2,walk⟩
  · have h : (t:ℝ) ≤ 4*k*n := by exact_mod_cast ht.trans small
    change (t:ℝ) * d ≤ _
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  intro j
  obtain ⟨⟨i,l⟩,il,e⟩ := mem_image.mp ((mem _).mp (inV j)).1
  obtain ⟨e1,e2⟩ := mem_product.mp il
  exact ⟨_,grid_mem hn (Nat.le_of_lt_succ (mem_range.mp e1)),
    _,grid_mem hn (Nat.le_of_lt_succ (mem_range.mp e2)),e⟩

#print axioms thin_band
#print axioms select_chain
end Motion
