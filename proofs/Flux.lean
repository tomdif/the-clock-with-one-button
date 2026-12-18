import Chains

/-! Row sums of signed differences detect a crossing. -/
noncomputable section
open Finset
namespace Motion

/-- Summing a balance law on adjacent squares cancels all internal sides. -/
theorem flux (n : ℕ) (H V : ℕ → ℕ → ℤ)
    (balance : ∀ i < n, ∀ j < n, H i (j+1) - H i j = V (i+1) j - V i j)
    (left : ∀ j < n, V 0 j = 0) (right : ∀ j < n, V n j = 0) :
    ∑ i ∈ range n, H i n = ∑ i ∈ range n, H i 0 := by
  have row (k : ℕ) (hk : k ≤ n) : ∑ i ∈ range n, H i k = ∑ i ∈ range n, H i 0 := by
    induction k with
    | zero => rfl
    | succ j ih =>
      have jl : j < n := hk
      rw [← ih jl.le, ← sub_eq_zero, ← sum_sub_distrib]
      calc
        _ = ∑ i ∈ range n, (V (i+1) j - V i j) :=
          sum_congr rfl (fun i hi => balance i (mem_range.mp hi) j jl)
        _ = V n j - V 0 j := sum_range_sub (fun i => V i j) n
        _ = 0 := by rw [left j jl, right j jl, sub_self]
  exact row n le_rfl

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
/-- A marker may vary freely except within cells whose levels straddle the threshold. -/
lemma square_balance (b m : X → ℤ) (u v w z : X)
    (force : b u ≠ b v ∨ b u ≠ b w ∨ b u ≠ b z → m v = m u ∧ m w = m u) :
    (b z-b w)*m w - (b v-b u)*m u = (b z-b v)*m v - (b w-b u)*m u := by
  by_cases h : b u ≠ b v ∨ b u ≠ b w ∨ b u ≠ b z
  · obtain ⟨hv,hw⟩ := force h
    rw [hv,hw]
    ring
  push Not at h
  simp [← h.1, ← h.2.1, ← h.2.2]

/-- The four corners are within δ of the level when opposite signs occur. -/
lemma hits_band {a x y z : X} {c δ : ℝ}
    (ne : (if dist x a < c then (0:ℤ) else 1) ≠ (if dist y a < c then (0:ℤ) else 1))
    (zx : dist z x ≤ δ) (zy : dist z y ≤ δ) :
    |dist z a - c| ≤ δ := by
  have l := dist_triangle z x a
  have r := dist_triangle z y a
  have l' := dist_triangle_left x a z
  have r' := dist_triangle_left y a z
  split at ne <;> split at ne <;> first | contradiction | rw [abs_le]; constructor <;> linarith
/-- A fine square grid with left and right edges on opposite sides admits a
bottom-to-top chain of band vertices, with length bounded by the band size. -/
theorem crossing {n : ℕ} {δ c : ℝ} (hd : 0 ≤ δ)
    (a : X) (W : ℕ → ℕ → X) (V : Finset X) (P : X → Prop)
    (close : ∀ i j k l : ℕ, i ≤ n → j ≤ n → k ≤ n → l ≤ n →
      i ≤ k+1 → k ≤ i+1 → j ≤ l+1 → l ≤ j+1 → dist (W i j) (W k l) ≤ δ)
    (left : ∀ j ≤ n, dist (W 0 j) a < c) (right : ∀ j ≤ n, c ≤ dist (W n j) a)
    (band : ∀ i ≤ n, ∀ j ≤ n, |dist (W i j) a - c| ≤ δ → W i j ∈ V)
    (bottom : ∀ i ≤ n, P (W i 0)) :
    ∃ r ≤ V.card, ∃ i ≤ n, Chain V P δ r (W i n) := by
  classical
  obtain ⟨r,hr,stable⟩ := stable_index V P hd
  refine ⟨r,hr,?_⟩
  by_contra! fail
  let b := fun z : X => if dist z a < c then (0:ℤ) else 1
  let m := fun z => if Chain V P δ r z then (1:ℤ) else 0
  have same (x y : X) (hx : x ∈ V) (hy : y ∈ V) (edge : dist x y ≤ δ) : m x = m y := by
    have iff : Chain V P δ r x ↔ Chain V P δ r y :=
      ⟨fun h => stable _ (h.extend hd hy edge),
        fun h => stable _ (h.extend hd hx (by rwa [dist_comm]))⟩
    simp only [m,iff]
  let H := fun i j => (b (W (i+1) j) - b (W i j)) * m (W i j)
  let D := fun i j => (b (W i (j+1)) - b (W i j)) * m (W i j)
  have balance : ∀ i < n, ∀ j < n, H i (j+1) - H i j = D (i+1) j - D i j := by
    intro i hi j hj
    apply square_balance
    intro change
    have corner (k l : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) (jl : j ≤ l) (lj : l ≤ j+1) :
        W k l ∈ V := by
      apply band k (by omega) l (by omega)
      rcases change with ne|ne|ne <;> apply hits_band ne <;> apply close <;> omega
    have cen := corner i j le_rfl (by omega) le_rfl (by omega)
    constructor <;> apply same _ _ (corner _ _ (by omega) (by omega) (by omega) (by omega)) cen <;>
      apply close <;> omega
  have bl (j : ℕ) (hj : j ≤ n) : b (W 0 j) = 0 := ite_eq_left (left j hj)
  have br (j : ℕ) (hj : j ≤ n) : b (W n j) = 1 := ite_eq_right (not_lt.mpr (right j hj))
  have eq := flux n H D balance (fun j hj => by simp [D,bl _ hj.le,bl _ (show j+1 ≤ n from hj)])
    (fun j hj => by simp [D,br _ hj.le,br _ (show j+1 ≤ n from hj)])
  have top : ∑ i ∈ range n, H i n = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [H,m,fail i (mem_range.mp hi).le]
  have low : ∑ i ∈ range n, H i 0 = 1 := by
    calc
      _ = ∑ i ∈ range n, (b (W (i+1) 0) - b (W i 0)) := by
        apply sum_congr rfl
        intro i hi
        have ni := mem_range.mp hi
        by_cases e : b (W i 0) = b (W (i+1) 0)
        · simp [H,e]
        have hit := hits_band e (show dist (W i 0) (W i 0) ≤ δ by simpa using hd)
          (by apply close <;> omega)
        have start : Chain V P δ r (W i 0) :=
          Chain.start hd (band _ ni.le _ (by omega) hit) (bottom _ ni.le)
        simp [H,m,start]
      _ = b (W n 0) - b (W 0 0) := sum_range_sub (fun i => b (W i 0)) n
      _ = 1 := by rw [br 0 (by omega),bl 0 (by omega),sub_zero]
  rw [top,low] at eq
  exact zero_ne_one eq

#print axioms flux
#print axioms crossing
end Motion
