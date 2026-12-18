import Collision
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! A single dense two-sided trajectory replaces reachability and closure.
The full ring structure of the rules is a consequence. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

theorem consequences [CompleteSpace X] (r : Record X) (it : Interpolate X) (inj : FaithfulMove X) :
    Reach X ∧ Compose X ∧ Exchange X := by
  obtain ⟨p,hp,d⟩ := r
  obtain ⟨T,_⟩ := finish_table p hp d
  exact ⟨table_reach T,table_composition T it inj,table_exchange T it inj⟩

theorem no_dense_line (e : X ≃ᵢ ℝ) (st : Still X) (ex : Explorer X) : False := by
  obtain ⟨u,p,d,step⟩ := ex
  let g := fun x => e x - e (p 0)
  have cg : Continuous g := e.continuous.sub continuous_const
  have onto : Function.Surjective g := fun z =>
    ⟨e.symm (z + e (p 0)),by unfold g; rw [e.apply_symm_apply,add_sub_cancel_right]⟩
  have next (i : ℤ) : g (p (i+1)) = offset e u + g (p i) := by
    unfold g
    rw [← step,line_shift e st]
    ring
  have eq : g ∘ p = fun i : ℤ => i • offset e u := by
    funext i
    simp only [Function.comp_apply,zsmul_eq_mul]
    induction i using Int.induction_on with
    | zero => simp [g]
    | succ n ih =>
      rw [next,ih,Int.cast_add,Int.cast_one]
      ring
    | pred n ih =>
      have l := next (-(n:ℤ)-1)
      rw [sub_add_cancel,ih] at l
      rw [Int.cast_sub,Int.cast_one]
      linarith
  have h := onto.denseRange.comp d cg
  rw [eq] at h
  exact not_denseRange_zsmul h

theorem explorer_of_record [CompleteSpace X] (r : Record X) : Explorer X := by
  obtain ⟨p,hp,d⟩ := r
  obtain ⟨T,_,op⟩ := finish_table p hp d
  exact ⟨T.translate (p 1),p,hp,fun i => (op 1 i).trans (congrArg p (add_comm _ _))⟩

/-- One dense distance-stationary record, no collisions for uniform moves,
and complete shortest-path geometry imply *all* of the integer arithmetic. -/
theorem record_forces_circle [Nontrivial X] [CompleteSpace X] (tr : Travel X)
    (r : Record X) (inj : FaithfulMove X) :
    Nonempty (Similar X S1) ∧ CompactSpace X ∧ Arithmetic X := by
  obtain ⟨h,cl,_⟩ := consequences r (interpolate_paths tr) inj
  rcases dichotomy tr h cl with ⟨⟨e⟩,_⟩|⟨c,_,_,kc,ar⟩
  · exact (no_dense_line e (still_parallel h (parallel_of_compose h cl))
      (explorer_of_record r)).elim
  exact ⟨c,kc,ar⟩

theorem addition_forces_circle [Nontrivial X] [CompleteSpace X] (tr : Travel X)
    (ex : Explorer X) (a : AdditiveReading X) :
    Nonempty (Similar X S1) ∧ CompactSpace X ∧ Arithmetic X := by
  have r := additive_repetition a
  exact record_forces_circle tr (record_of_repetition r ex) (repeatable_injective r)

theorem circle_record : Record S1 := by
  let v := circleMk (Real.sqrt 2)
  refine ⟨fun i => i • v,?_,?_⟩
  · apply (AddCircle.denseRange_zsmul_coe_iff (a:=Real.sqrt 2) (p:=1)).mpr
    rw [div_one]
    exact irrational_sqrt_two
  intro i j k
  simp only [add_zsmul,dist_add_right]

theorem single_record_iff [Nontrivial X] [CompleteSpace X] (tr : Travel X) :
    (Explorer X ∧ AdditiveReading X) ↔ Nonempty (Similar X S1) := by
  constructor
  · rintro ⟨ex,a⟩
    exact (addition_forces_circle tr ex a).1
  rintro ⟨e⟩
  obtain ⟨u,p,d,step⟩ := explorer_of_record circle_record
  obtain ⟨n,hn,_⟩ := e.arithmetic circle_arithmetic
  refine ⟨⟨e.back u, e.toHomeomorph.symm ∘ p,
    e.toHomeomorph.symm.surjective.denseRange.comp d e.toHomeomorph.symm.continuous,?_⟩,
    n,hn.1.1⟩
  intro i
  simp only [Similar.back,Function.comp_apply,e.toHomeomorph.apply_symm_apply,step]

#print axioms consequences
#print axioms no_dense_line
#print axioms explorer_of_record
#print axioms record_forces_circle
#print axioms addition_forces_circle
#print axioms circle_record
#print axioms single_record_iff
end Motion
