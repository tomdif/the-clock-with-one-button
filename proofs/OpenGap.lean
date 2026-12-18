import Lap

/-! A circuit whose opposite points stay apart must approach every point
of the circle. Otherwise an unoccupied gap allows the circuit to be cut
open into real coordinates. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

lemma arc_gap {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    dist (circleMk t) (circleMk s) = min |t-s| (1-|t-s|) := by
  have ordered (t s : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
      (le : s ≤ t) : dist (circleMk t) (circleMk s) = min |t-s| (1-|t-s|) := by
    by_cases small : |t-s| ≤ 1/2
    · rw [short t s small,min_eq_left (by linarith)]
    rw [abs_of_nonneg (sub_nonneg.mpr le)] at small ⊢
    have eq : circleMk t = circleMk (t-1) := by rw [map_sub,circleMk_one,sub_zero]
    rw [eq,short _ _ (by rw [abs_le]; constructor <;> linarith [ht.2,hs.1]),
      abs_of_nonpos (by linarith [ht.2,hs.1]),min_eq_right (by linarith)]
    ring
  rcases le_total s t with l|l
  · exact ordered _ _ ht hs l
  rw [dist_comm,abs_sub_comm]
  exact ordered _ _ hs ht l

lemma coordinate (w z : S1) :
    ∃ t ∈ Icc (0:ℝ) 1, circleMk t = z-w ∧ dist z w = min t (1-t) := by
  obtain ⟨s,hs,eq⟩ := lift_small (z-w)
  have find : ∃ t ∈ Icc (0:ℝ) 1, circleMk t = z-w := by
    obtain ⟨l,r⟩ := abs_le.mp hs
    rcases le_total 0 s with a|a
    · exact ⟨s,⟨a,by linarith⟩,eq⟩
    exact ⟨s+1,⟨by linarith,by linarith⟩,by rw [map_add,circleMk_one,add_zero,eq]⟩
  obtain ⟨t,ht,et⟩ := find
  refine ⟨t,ht,et,?_⟩
  have h := arc_gap ht (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rwa [et,map_zero,dist_zero_right,← dist_eq_norm,sub_zero,abs_of_nonneg ht.1] at h

lemma gap_edges {X : Type*} [MetricSpace X] {f : X → S1} {w : S1} {r : ℝ}
    (miss : ∀ x, r ≤ dist (f x) w) :
    ∃ g : X → ℝ, (∀ x y, dist (f x) (f y) ≤ |g x-g y|) ∧
      ∀ x y, dist (f x) (f y) < r → |g x-g y| = dist (f x) (f y) := by
  choose g hg rep eq using fun x => coordinate w (f x)
  have d (x y : X) :
      dist (f x) (f y) = min |g x-g y| (1-|g x-g y|) := by
    have a := arc_gap (hg x) (hg y)
    rwa [rep,rep,dist_sub_right] at a
  refine ⟨g,fun x y => (d x y).trans_le (min_le_left _ _),?_⟩
  intro x y e
  have l : r ≤ 1 - |g x-g y| := by
    have u := (le_min_iff.mp ((miss x).trans_eq (eq x))).2
    have v := (le_min_iff.mp ((miss y).trans_eq (eq y))).2
    rcases le_total (g x) (g y) with t|t
    · rw [abs_of_nonpos (sub_nonpos.mpr t)]; linarith [(hg x).1]
    rw [abs_of_nonneg (sub_nonneg.mpr t)]; linarith [(hg y).1]
  rw [d] at e ⊢
  rcases le_total |g x-g y| (1-|g x-g y|) with h|h
  · exact (min_eq_left h).symm
  rw [min_eq_right h] at e
  exact (l.not_gt e).elim

/-- A sign must switch somewhere, and a single step changes it very little. -/
theorem cross_sign {u : ℕ → ℝ} {m : ℕ} {δ : ℝ} (pos : 0 < δ)
    (step : ∀ i, |u i-u (i+1)| < δ) (last : u m = -u 0) :
    ∃ i, |u i| < δ := by
  by_contra! away
  have same (i : ℕ) : 0 < u i ↔ 0 < u 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      obtain ⟨l,r⟩ := abs_lt.mp (step i)
      constructor
      · intro h
        have t := away (i+1)
        rw [abs_of_pos h] at t
        linarith
      intro h
      have t := away i
      rw [abs_of_pos h] at t
      linarith
  have endSign := same m
  rw [last] at endSign
  have nz := away 0
  rcases le_total 0 (u 0) with l|l
  · rw [abs_of_nonneg l] at nz
    linarith [endSign.mpr (by linarith)]
  rw [abs_of_nonpos l] at nz
  linarith [endSign.mp (by linarith)]

#print axioms cross_sign
end Motion
