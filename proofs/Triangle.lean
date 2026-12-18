import Return

/-! One strict triangle selects the circle and fixes the scale exactly. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

def StrictSides (r s t : ℝ) : Prop := r < s+t ∧ s < r+t ∧ t < r+s

def Strict (x y z : X) := StrictSides (dist x z) (dist y z) (dist x y)

def perimeter (x y z : X) := dist x z + dist y z + dist x y

lemma StrictSides.pos {r s t : ℝ} (h : StrictSides r s t) : 0 < r := by
  obtain ⟨u,v,w⟩ := h
  linarith

lemma StrictSides.diff {r s t : ℝ} (h : StrictSides r s t) : |r-s| < t := by
  obtain ⟨u,v,w⟩ := h
  rw [abs_lt]
  constructor <;> linarith

theorem line_has_no_triangle (x y z : ℝ) : ¬ Strict x y z := by
  simp only [Strict,StrictSides,Real.dist_eq]
  intro h
  obtain ⟨l,r,t⟩ := h
  rcases le_total x z with a|a <;> rcases le_total y z with b|b <;>
    rcases le_total x y with c|c <;>
    first | rw [abs_of_nonpos (sub_nonpos.mpr a)] at l r t | rw [abs_of_nonneg (sub_nonneg.mpr a)] at l r t
  all_goals
    first | rw [abs_of_nonpos (sub_nonpos.mpr b)] at l r t | rw [abs_of_nonneg (sub_nonneg.mpr b)] at l r t
    first | rw [abs_of_nonpos (sub_nonpos.mpr c)] at l r t | rw [abs_of_nonneg (sub_nonneg.mpr c)] at l r t
    linarith

theorem circle_has_triangle :
    Strict (circleMk (1/3)) (circleMk (-(1/3))) (0 : S1) := by
  unfold Strict StrictSides
  rw [dist_zero_right,dist_zero_right,circleMk_norm_eq_abs (by norm_num),
    circleMk_norm_eq_abs (by norm_num),across (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

lemma two_arcs (x y : S1) :
    dist x y = |‖x‖ - ‖y‖| ∨
      dist x y = min (‖x‖+‖y‖) (1-(‖x‖+‖y‖)) := by
  have hx : ‖x‖ ∈ Icc (0:ℝ) (1/2) := ⟨norm_nonneg _,by rw [← dist_zero_right]; exact circle_span.1 _ _⟩
  have hy : ‖y‖ ∈ Icc (0:ℝ) (1/2) := ⟨norm_nonneg _,by rw [← dist_zero_right]; exact circle_span.1 _ _⟩
  have bd : |‖x‖ - ‖y‖| ≤ 1/2 := by
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rcases two_choices x with u|u <;> rcases two_choices y with v|v
  · left
    exact (congrArg₂ dist u v).trans (short _ _ bd)
  · right
    exact (congrArg₂ dist u v).trans (across hx hy)
  · right
    rw [dist_comm,add_comm ‖x‖]
    exact (congrArg₂ dist v u).trans (across hy hx)
  left
  apply (congrArg₂ dist u v).trans
  have eq : |(-‖x‖) - (-‖y‖)| = |‖x‖ - ‖y‖| := by rw [neg_sub_neg,abs_sub_comm]
  exact (short _ _ (eq.trans_le bd)).trans eq

theorem circle_perimeter {x y z : S1} (h : Strict x y z) : perimeter x y z = 1 := by
  have e := two_arcs (x-z) (y-z)
  rw [dist_sub_right,← dist_eq_norm,← dist_eq_norm] at e
  change StrictSides (dist x z) (dist y z) (dist x y) at h
  rcases e with e|e
  · exact False.elim (h.diff.ne e.symm)
  unfold perimeter
  have lt := h.2.2
  rcases le_total (dist x z + dist y z) (1-(dist x z + dist y z)) with l|l
  · rw [min_eq_left l] at e; linarith
  rw [min_eq_right l] at e
  linarith

theorem calibrated (e : Similar X S1) {x y z : X} (h : Strict x y z) :
    perimeter x y z = e.unit := by
  have s : Strict (e.toHomeomorph x) (e.toHomeomorph y) (e.toHomeomorph z) := by
    unfold Strict StrictSides
    simp only [e.factor,← add_div,div_lt_div_iff_of_pos_right e.pos]
    exact h
  have eq := circle_perimeter s
  unfold perimeter at eq ⊢
  rwa [e.factor,e.factor,e.factor,← add_div,← add_div,div_eq_iff e.pos.ne',one_mul] at eq

#print axioms line_has_no_triangle
#print axioms circle_has_triangle
#print axioms circle_perimeter
#print axioms calibrated
end Motion
