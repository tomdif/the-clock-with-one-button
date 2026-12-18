import Local
import CircleIntegerGeometry

/-! Non-vacuity. The metric circle realizes the stated principles. -/
open Set Metric CircleIntegerGeometry
noncomputable section
namespace Motion

lemma lift_small (x : S1) : ∃ t : ℝ, |t| ≤ 1/2 ∧ circleMk t = x := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨v - (round v : ℝ), abs_sub_round _, ?_⟩
  rw [map_sub, circleMk_intCast, sub_zero]
  rfl

lemma short (s t : ℝ) (h : |s-t| ≤ 1/2) : dist (circleMk s) (circleMk t) = |s-t| := by
  rw [dist_eq_norm, ← map_sub, circleMk_norm_eq_abs h]

lemma across {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2)) (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    dist (circleMk s) (circleMk (-t)) = min (s+t) (1-(s+t)) := by
  obtain ⟨s0,s1⟩ := hs
  obtain ⟨t0,t1⟩ := ht
  by_cases e : s+t ≤ 1/2
  · rw [short _ _ (by rw [abs_le]; constructor <;> linarith),
        abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    linarith
  have h : circleMk (-t) = circleMk (1-t) := by rw [map_sub, circleMk_one, map_neg, zero_sub]
  rw [h, short _ _ (by rw [abs_le]; constructor <;> linarith),
    abs_of_nonpos (by linarith), min_eq_right (by linarith)]
  linarith

lemma circle_ends : circleMk (-(1/2)) = circleMk (1/2) := by
  rw [show -(1/2 : ℝ) = 1/2 - 1 by norm_num, map_sub, circleMk_one, sub_zero]

lemma two_choices (x : S1) : x = circleMk ‖x‖ ∨ x = circleMk (-‖x‖) := by
  obtain ⟨s, hs, rfl⟩ := lift_small x
  rw [circleMk_norm_eq_abs hs]
  rcases le_total 0 s with p|p
  · exact Or.inl (by rw [abs_of_nonneg p])
  exact Or.inr (by rw [abs_of_nonpos p, neg_neg])

theorem circle_span : Span S1 := by
  constructor
  · intro x y
    rw [dist_eq_norm]
    simpa using (AddCircle.norm_le_half_period (1:ℝ) one_ne_zero (x := x-y))
  exact ⟨circleMk (1/2), 0, by rw [dist_zero_right, circleMk_norm_eq_abs (by norm_num)]; norm_num⟩

theorem circle_mobile : Mobile S1 := by
  intro x y
  exact ⟨IsometryEquiv.addLeft (y-x), by rw [IsometryEquiv.addLeft_apply, sub_add_cancel]⟩

theorem circle_travel : Travel S1 := by
  intro x y
  have d : dist x y = ‖y-x‖ := by rw [dist_comm, dist_eq_norm]
  have B := circle_span.1 x y
  rcases two_choices (y-x) with p|p
  · refine ⟨fun t => circleMk t + x, ?_, ?_, ?_⟩
    · simp
    · rw [d, ← p, sub_add_cancel]
    · rintro s ⟨s0,sd⟩ t ⟨t0,td⟩
      rw [dist_add_right, short _ _ (by rw [abs_le]; constructor <;> linarith)]
  · refine ⟨fun t => circleMk (-t) + x, ?_, ?_, ?_⟩
    · simp
    · rw [d, ← p, sub_add_cancel]
    · rintro s ⟨s0,sd⟩ t ⟨t0,td⟩
      rw [dist_add_right, short _ _ (by rw [abs_le]; constructor <;> linarith),
          show -s - -t = -(s-t) by ring, abs_neg]
/-- Short trips from near one eighth to near three eighths must pass one quarter. -/
theorem circle_gate : Gate S1 := by
  let a := circleMk (1/8)
  let b := circleMk (3/8)
  refine ⟨a, b, circleMk (1/4), 1/32, by norm_num, ?_⟩
  intro p q hp hq f hf
  have da : dist a 0 = 1/8 := by
    unfold a
    rw [dist_zero_right, circleMk_norm_eq_abs (by norm_num)]
    norm_num
  have db : dist b 0 = 3/8 := by
    unfold b
    rw [dist_zero_right, circleMk_norm_eq_abs (by norm_num)]
    norm_num
  have ab : dist a b = 1/4 := by
    unfold a b
    rw [short _ _ (by norm_num)]
    norm_num
  have lo := dist_triangle p a 0
  have hi := dist_triangle b q 0
  rw [dist_comm b q] at hi
  have ct : ContinuousOn (fun t => dist (f t) 0) (Icc 0 (dist p q)) :=
    (continuous_id.dist (continuous_const (y := (0:S1)))).comp_continuousOn hf.cont
  have inter : (1:ℝ)/4 ∈ Icc (dist (f 0) 0) (dist (f (dist p q)) 0) := by
    rw [hf.start, hf.finish]
    constructor <;> linarith
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc dist_nonneg ct inter
  change dist (f t) 0 = 1/4 at eq
  rw [dist_zero_right] at eq
  refine ⟨t,ht,?_⟩
  rcases two_choices (f t) with e|e
  · rwa [eq] at e
  rw [eq] at e
  have far : dist (f t) a = 3/8 := by
    unfold a
    rw [e, short _ _ (by norm_num)]
    norm_num
  have l := dist_triangle (f t) p a
  have m := dist_triangle p a q
  have n := dist_triangle a b q
  rw [dist_comm b q] at n
  rw [hf.left ht] at l
  linarith [ht.2]

#print axioms circle_span
#print axioms circle_mobile
#print axioms circle_travel
#print axioms circle_gate
end Motion
