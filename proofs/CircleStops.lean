import Minimum

/-! Sharpness. A circle reaches the lower bound at every origin. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X}

lemma two_same_sign (x y : S1)
    (sign : (x = circleMk ‖x‖ ∧ y = circleMk ‖y‖) ∨
      (x = circleMk (-‖x‖) ∧ y = circleMk (-‖y‖))) : dist x y = |‖x‖ - ‖y‖| := by
  have bd : |‖x‖ - ‖y‖| ≤ 1/2 := by
    have l := circle_span.1 x 0
    have r := circle_span.1 y 0
    rw [dist_zero_right] at l r
    rw [abs_le]
    constructor <;> linarith [norm_nonneg x,norm_nonneg y]
  rcases sign with ⟨u,v⟩|⟨u,v⟩
  · exact (congrArg₂ dist u v).trans (short _ _ bd)
  have eq : |(-‖x‖) - (-‖y‖)| = |‖x‖ - ‖y‖| := by rw [neg_sub_neg,abs_sub_comm]
  exact (congrArg₂ dist u v).trans ((short _ _ (eq.trans_le bd)).trans eq)

theorem circle_minimum (a : S1) : NoThree a := by
  intro x y z
  have eq := fun (x y : S1) => two_same_sign (x-a) (y-a)
  have straight (x y : S1)
      (sign : (x-a = circleMk ‖x-a‖ ∧ y-a = circleMk ‖y-a‖) ∨
        (x-a = circleMk (-‖x-a‖) ∧ y-a = circleMk (-‖y-a‖))) : ¬ Apart a x y := by
    have h := eq x y sign
    rw [dist_sub_right,← dist_eq_norm,← dist_eq_norm] at h
    exact fun u => (ne_of_lt u) h.symm
  rintro ⟨l,r,t⟩
  rcases two_choices (x-a) with p|p <;> rcases two_choices (y-a) with q|q <;>
    rcases two_choices (z-a) with s|s <;>
    first | exact straight x y (.inl ⟨p,q⟩) l | exact straight x y (.inr ⟨p,q⟩) l
          | exact straight x z (.inl ⟨p,s⟩) r | exact straight x z (.inr ⟨p,s⟩) r
          | exact straight y z (.inl ⟨q,s⟩) t | exact straight y z (.inr ⟨q,s⟩) t

lemma EndPair.route (h : EndPair a b) {x y : X} (f : ¬ Apart a x y) :
    ViaTwo a b x y (dist a b) := by
  have r := le_of_not_gt f
  rcases le_total (dist x a) (dist y a) with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at r
    exact Or.inl (by rw [dist_comm a x]; linarith [h y])
  rw [abs_of_nonneg (sub_nonneg.mpr l)] at r
  exact Or.inr (by rw [dist_comm a y,dist_comm y x]; linarith [h x])

theorem circle_no_detour : NoDetour S1 := by
  intro a
  let b := circleMk (1/2)+a
  have len : dist a b = 1/2 := by
    have l : dist b a = dist (circleMk (1/2)) 0 := by
      simpa only [zero_add] using dist_add_right (circleMk (1/2)) 0 a
    rw [dist_comm,l,dist_zero_right,circleMk_norm_eq_abs (by norm_num)]
    norm_num
  have op : EndPair a b := by
    intro x
    have h := perimeter_bound a b x
    rw [dist_comm a x,dist_comm b x] at h
    exact le_antisymm (by linarith) (dist_triangle_left _ _ _)
  refine ⟨b,fun x y z => ?_⟩
  by_cases l : Apart a x y
  · by_cases r : Apart a x z
    · exact Or.inr (Or.inr (op.route (fun k => circle_minimum a x y z ⟨l,r,k⟩)))
    exact Or.inr (Or.inl (op.route r))
  exact Or.inl (op.route l)

theorem Similar.no_detour (e : Similar X S1) : NoDetour X := by
  intro a
  obtain ⟨w,h⟩ := circle_no_detour (e.toHomeomorph a)
  obtain ⟨b,rfl⟩ := e.toHomeomorph.surjective w
  refine ⟨b,fun x y z => ?_⟩
  have h' := h (e.toHomeomorph x) (e.toHomeomorph y) (e.toHomeomorph z)
  simp only [ViaTwo,e.factor,← add_div,div_le_div_iff_of_pos_right e.pos] at h'
  exact h'

#print axioms circle_minimum
#print axioms circle_no_detour
#print axioms Similar.no_detour
end Motion
