import Units

/-! Existence of a normalized metric. No diameter attainment or unit is
required among the premises. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

structure Resized (X : Type*) (c : {t : ℝ // 0 < t}) where
  raw : X

variable {X : Type*} [MetricSpace X] (c : {t : ℝ // 0 < t})

instance : MetricSpace (Resized X c) where
  dist x y := dist x.raw y.raw / c.val
  dist_self := by intro x; simp
  dist_comm := by intro x y; rw [dist_comm x.raw]
  dist_triangle := by
    intro x y z
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) c.property.le
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    have d : dist x y / c.val = 0 := h
    have eq := dist_eq_zero.mp ((div_eq_zero_iff.mp d).resolve_right c.property.ne')
    rw [eq]

def resize (X : Type*) [MetricSpace X] (c : {t : ℝ // 0 < t}) : Similar X (Resized X c) where
  toFun := Resized.mk
  invFun := Resized.raw
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    exact ⟨ε*c.val,mul_pos he c.property,fun _ d => (div_lt_iff₀ c.property).mpr d⟩
  continuous_invFun := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    exact ⟨ε/c.val,div_pos he c.property,fun _ d => (div_lt_div_iff_of_pos_right c.property).mp d⟩
  unit := c.val
  pos := c.property
  factor := fun _ _ => rfl

theorem normalize [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X)
    (fin : FiniteSpan X) : ∃ c : {t : ℝ // 0 < t}, Span (Resized X c) := by
  let := compact_of_composition tr h cl fin
  obtain ⟨⟨a,b⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set (X × X)).Nonempty)
    (continuous_fst.dist continuous_snd).continuousOn
  have bound (x y : X) : dist x y ≤ dist a b := hm (mem_univ (x,y))
  obtain ⟨u,v,ne⟩ := exists_pair_ne X
  have pos := (dist_pos.mpr ne).trans_le (bound u v)
  let d : {t : ℝ // 0 < t} := ⟨2*dist a b,by positivity⟩
  refine ⟨d,?_,⟨a⟩,⟨b⟩,?_⟩
  · intro x y
    change dist x.raw y.raw / (2*dist a b) ≤ 1/2
    rw [div_le_iff₀ (by positivity)]
    linarith [bound x.raw y.raw]
  change dist a b / (2*dist a b) = 1/2
  rw [div_eq_iff (by positivity : 2*dist a b ≠ 0)]
  ring

/-- The metric and topology are identified by one and the same map. -/
theorem bounded_circle [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X)
    (fin : FiniteSpan X) : Nonempty (Similar X S1) := by
  obtain ⟨c,sc⟩ := normalize tr h cl fin
  let e := resize X c
  obtain ⟨g⟩ := normalized_circle sc (e.travels tr) (e.reaches h) (e.composes cl)
  exact ⟨⟨e.toHomeomorph.trans g.toHomeomorph,e.unit,e.pos,
    fun x y => (g.dist_eq _ _).trans (e.factor x y)⟩⟩

#print axioms normalize
#print axioms bounded_circle
end Motion
