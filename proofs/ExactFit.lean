import Coverage

/-! At zero error, connectedness alone suffices to recover the whole space.
There is no prior completeness assumption. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {D : ℝ}

lemma onto_scale {f : X → S1} {C : ℝ} (pos : 0 < C) (onto : Function.Surjective f)
    (d : ∀ x y, dist x y = C*dist (f x) (f y)) :
    ∃ e : Similar X S1, e.unit = C := by
  have cont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨C*ε,mul_pos pos he,fun y hy => ?_⟩
    rwa [d,mul_lt_mul_iff_right₀ pos] at hy
  have inj : Function.Injective f := by
    intro x y e
    apply dist_eq_zero.mp
    rw [d,e,dist_self,mul_zero]
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have inv : Continuous e.symm := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨ε/C,div_pos he pos,fun y hy => ?_⟩
    have eq (z : S1) : f (e.symm z) = z := e.apply_symm_apply z
    rw [d,eq,eq,mul_comm]
    exact (lt_div_iff₀ pos).mp hy
  refine ⟨⟨⟨e,cont,inv⟩,C,pos,?_⟩,rfl⟩
  intro x y
  change dist (f x) (f y) = _
  rw [d,mul_div_cancel_left₀ _ pos.ne']

theorem exact_bearings [PreconnectedSpace X] {a : X} (g : Bearings a D 0) :
    (∃ e : Similar X S1, e.unit = 2*D) ∧ Arithmetic X := by
  have pos := g.pos
  obtain ⟨z,hz⟩ := g.middle (by linarith)
  let f := dial a z D
  have fit := g.distortion hz
  have h : ∀ x y, dist x y = 2*D*dist (f x) (f y) := by
    intro x y
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [f] using fit x y))
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨x,l⟩ := full_image g f fit w
    rw [mul_zero] at l
    exact ⟨x,dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right l
      (by positivity : 0 < 2*D)) dist_nonneg)⟩
  obtain ⟨e,eq⟩ := onto_scale (by positivity : 0 < 2*D) surj h
  exact ⟨⟨e,eq⟩,e.arithmetic circle_arithmetic⟩

theorem exact_stops [ConnectedSpace X] (p : 0 < D) (s : Stops X D 0) :
    (∃ e : Similar X S1, e.unit = 2*D) ∧ Arithmetic X := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  exact exact_bearings (stops_bearings s p le_rfl a)

#print axioms exact_bearings
#print axioms exact_stops
end Motion
