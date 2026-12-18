import Radii
import Triangle

/-! Approximate intermediate values and coverage of all circular coordinates. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {D ε : ℝ}

lemma perimeter_bound (x y z : S1) : dist x z + dist y z + dist x y ≤ 1 := by
  by_cases h : Strict x y z
  · exact (circle_perimeter h).le
  unfold Strict StrictSides at h
  by_contra! fail
  exact h ⟨by linarith [circle_span.1 x z],by linarith [circle_span.1 y z],
    by linarith [circle_span.1 x y]⟩

theorem quarter_choice (w t : S1) :
    ∃ u : S1, (u = w ∨ dist u w = 1/2) ∧
      dist t u = |dist t (circleMk (1/4)+w) - 1/4| := by
  let v := circleMk (1/4)+w
  have bound := circle_span.1 t v
  rw [dist_eq_norm] at bound
  have small : |‖t-v‖ - 1/4| ≤ 1/2 := by
    rw [abs_le];constructor <;> linarith [norm_nonneg (t-v)]
  rcases two_choices (t-v) with e|e
  · refine ⟨circleMk (1/4)+v,Or.inr ?_,?_⟩
    · rw [show circleMk (1/4) + v = circleMk (1/2)+w by
        unfold v; rw [← add_assoc,← map_add]; norm_num,
        show dist (circleMk (1/2)+w) w = dist (circleMk (1/2)) 0 by
          simpa only [zero_add] using dist_add_right (circleMk (1/2)) 0 w,
        dist_zero_right,circleMk_norm_eq_abs (by norm_num)]
      norm_num
    change dist t (circleMk (1/4)+v) = |dist t v - 1/4|
    rw [dist_eq_norm t v,← dist_sub_right t _ v,add_sub_cancel_right]
    exact (congrArg (fun q => dist q (circleMk (1/4))) e).trans (short _ _ small)
  refine ⟨w,Or.inl rfl,?_⟩
  have sub : w - v = circleMk (-(1/4)) := by
    unfold v
    rw [map_neg]
    abel
  change dist t w = |dist t v - 1/4|
  rw [dist_eq_norm t v,← dist_sub_right t _ v,sub]
  have h : |(-‖t-v‖) - (-(1/4))| = |‖t-v‖ - 1/4| := by rw [neg_sub_neg,abs_sub_comm]
  exact (congrArg (fun q => dist q (circleMk (-(1/4)))) e).trans
    ((short _ _ (h.trans_le small)).trans h)

/-- A jump across the entire middle band would disconnect the original space. -/
theorem approximate_middle [PreconnectedSpace X] (t : X → ℝ) (pos : 0 ≤ ε)
    (near : ∀ x y, |t x-t y| ≤ dist x y + 12*ε)
    (x y : X) (mid : |t x + t y - D| ≤ 13*ε) : ∃ z, |t z-D/2| ≤ 7*ε := by
  by_contra! away
  let h := fun z => if t z < D/2 then (0:ℝ) else 1
  have gap (u : X) : t u < D/2 - 7*ε ∨ D/2 + 7*ε < t u := by
    have g := away u
    rcases le_total (t u) (D/2) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at g
      left;linarith
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at g
    right;linarith
  have cont : Continuous h := by
    apply Metric.continuous_iff.mpr
    intro u r hr
    have p := away u
    refine ⟨|t u-D/2|-7*ε,by linarith,?_⟩
    intro v hv
    have a := abs_le.mp (near v u)
    have eq : h v = h u := by
      unfold h
      rcases gap u with l|l
      · rw [abs_of_neg (by linarith : t u-D/2 < 0)] at hv
        rw [ite_eq_left (by rcases gap v with h|h <;> linarith),ite_eq_left (by linarith)]
      rw [abs_of_pos (by linarith : 0 < t u-D/2)] at hv
      rw [ite_eq_right (by rcases gap v with h|h <;> linarith),ite_eq_right (by linarith)]
    rwa [eq,dist_self]
  have absurd (a b : X) (l : t a < D/2 - 7*ε) (r : D/2 + 7*ε < t b) : False := by
    have l' : h a = 0 := ite_eq_left (by linarith)
    have r' : h b = 1 := ite_eq_right (by linarith)
    obtain ⟨u,hu⟩ := intermediate_value_univ a b cont (show (1:ℝ)/2 ∈ Icc (h a) (h b)
      from by rw [l',r']; constructor <;> norm_num)
    unfold h at hu
    split at hu <;> norm_num at hu
  obtain ⟨l,r⟩ := abs_le.mp mid
  rcases gap x with g|g <;> rcases gap y with k|k
  · linarith
  · exact absurd x y g k
  · exact absurd y x k g
  linarith

#print axioms quarter_choice
#print axioms approximate_middle
end Motion
