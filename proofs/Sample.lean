import Certificate

/-! A converse for samples. The metric relation need only cover both sides. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {D ε : ℝ}

lemma stop_end {a b : X} (h : ∀ x y z, ViaTwo a b x y (dist a b) ∨
    ViaTwo a b x z (dist a b) ∨ ViaTwo a b y z (dist a b)) : EndPair a b := by
  intro u
  have l : ViaTwo a b u u (dist a b) := by simpa only [or_self] using h u u u
  exact le_antisymm (by rw [dist_comm u a]; simpa [ViaTwo] using l) (dist_triangle_left _ _ _)

theorem sample_converse (s : MatchCircle X D ε) (p : 0 < D) (q : 0 < ε) :
    SampleTest X (D+ε) (2*ε) := by
  obtain ⟨R,left,right,f⟩ := s
  have mul : 0 ≤ 2*D := by positivity
  have direct {a b x y : X} {u v w z : S1} (ha : R a u) (hb : R b v)
      (hx : R x w) (hy : R y z) (route : ViaTwo u v w z (dist u v)) :
      ViaTwo a b x y ((D+ε)+2*ε) := by
    have max := mul_le_mul_of_nonneg_left (circle_span.1 u v) mul
    rcases route with l|l
    · left
      linarith [mul_le_mul_of_nonneg_left l mul,(abs_le.mp (f _ _ _ _ ha hx)).2,
        (abs_le.mp (f _ _ _ _ hx hy)).2,(abs_le.mp (f _ _ _ _ hy hb)).2]
    right
    linarith [mul_le_mul_of_nonneg_left l mul,(abs_le.mp (f _ _ _ _ ha hy)).2,
      (abs_le.mp (f _ _ _ _ hy hx)).2,(abs_le.mp (f _ _ _ _ hx hb)).2]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    obtain ⟨u,hu⟩ := left x
    obtain ⟨v,hv⟩ := left y
    linarith [(abs_le.mp (f _ _ _ _ hu hv)).2,mul_le_mul_of_nonneg_left (circle_span.1 u v) mul]
  · intro a
    obtain ⟨u,hu⟩ := left a
    obtain ⟨v,h⟩ := circle_no_detour u
    obtain ⟨b,hb⟩ := right v
    have diam : dist u v = 1/2 := by
      obtain ⟨_,e,g,r⟩ := circle_span
      exact le_antisymm (circle_span.1 u v) (r ▸ (stop_end h).bound e g)
    refine ⟨b,?_,?_⟩
    · have near := f _ _ _ _ hu hb
      rw [diam] at near
      linarith [(abs_le.mp near).1]
    intro x y z
    obtain ⟨X',hx⟩ := left x
    obtain ⟨Y',hy⟩ := left y
    obtain ⟨Z',hz⟩ := left z
    exact (h X' Y' Z').imp (direct hu hb hx hy) (Or.imp (direct hu hb hx hz) (direct hu hb hy hz))
  choose t ht using right
  obtain ⟨n,large⟩ := exists_nat_gt (D/ε)
  have pos : 0 < (n:ℝ) := (by positivity : 0 < D/ε).trans large
  have pn : 0 < n := by exact_mod_cast pos
  let u : ℕ → X := fun i => t (mark n i)
  refine ⟨u 0,u n,?_,u,n,rfl,rfl,?_⟩
  · have h := f _ _ _ _ (ht (mark n 0)) (ht (mark n n))
    rw [mark_gap pn (by omega) (by omega),Nat.cast_zero,sub_zero,
      show (n:ℝ)/(2*n) = 1/2 by field_simp] at h
    exact (by unfold u;linarith [(abs_le.mp h).1])
  intro i hi
  have h := f _ _ _ _ (ht (mark n i)) (ht (mark n (i+1)))
  rw [mark_gap pn (by omega) (by omega),Nat.cast_succ,add_sub_cancel_left,
    show 2*D*(1/(2*(n:ℝ))) = D/n by field_simp] at h
  have small : D/n < ε := by
    rw [div_lt_iff₀ pos]
    linarith [(div_lt_iff₀ q).mp large]
  unfold u
  linarith [(abs_le.mp h).2]

#print axioms sample_converse
end Motion
