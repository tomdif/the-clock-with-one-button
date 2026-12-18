import Half
import Scale

/-! A choice-free circle criterion. Lengths can use arbitrary units. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def Arithmetic (X : Type*) [MetricSpace X] : Prop :=
  ∃! n : Rule X ≃ ℤ, Reads n ∧
    (∀ F, n F ≠ 0 → Nat.card (Erased F) = (n F).natAbs) ∧
    (∀ F G, Erased F ⊆ Erased G ↔ n F ∣ n G) ∧
    (∀ F G, Before F G ↔ n F ≤ n G)

theorem circle_realizes : Reach S1 ∧ Compose S1 := by
  let e : S1 ≃ᵢ S1 := IsometryEquiv.refl _
  constructor
  · intro x y
    refine ⟨turn e (e y - e x),e.injective ?_⟩
    rw [turn_apply,sub_add_cancel]
  intro u v
  exact ⟨turn e (amount e u + amount e v),
    (follows_iff e circle_travel _ _ _).mpr (amount_turn e _)⟩

theorem circle_arithmetic : Arithmetic S1 :=
  (automatic_arithmetic circle_span circle_travel circle_realizes.1 circle_realizes.2).2.2.2

theorem Similar.arithmetic (e : Similar X Y) (arith : Arithmetic Y) : Arithmetic X := by
  obtain ⟨n,⟨hn,card,dvd,_⟩,_⟩ := arith
  have h := e.reads hn
  refine ⟨e.onRules.trans n,⟨h,?_,?_,order_test h⟩,fun m hm => unique_label m _ hm.1 h⟩
  · intro F hf
    exact (e.erased_count F).trans (card _ hf)
  intro F G
  exact (e.erased_le F G).trans (dvd _ _)

lemma Arithmetic.no_half (arith : Arithmetic X) : ¬ Halves X := by
  obtain ⟨_,h,_⟩ := arith
  exact arithmetic_indivisible h.1

lemma Similar.finite_circle (e : Similar X S1) : FiniteSpan X := by
  refine ⟨(1/2)*e.unit,?_⟩
  intro x y
  have d := circle_span.1 (e.toHomeomorph x) (e.toHomeomorph y)
  rwa [e.factor,div_le_iff₀ e.pos] at d

theorem finite_of_no_half [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X)
    (bad : ¬ Halves X) : FiniteSpan X := by
  by_contra inf
  obtain ⟨e⟩ := unbounded_line tr h cl inf
  exact bad (line_halves e (still_parallel h (parallel_of_compose h cl)))

/-- No ambient group, dimension, size or boundedness hypothesis. -/
theorem dichotomy [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X) :
    (Nonempty (X ≃ᵢ ℝ) ∧ Halves X ∧ ¬ FiniteSpan X ∧ ¬ Arithmetic X) ∨
    (Nonempty (Similar X S1) ∧ ¬ Halves X ∧ FiniteSpan X ∧ CompactSpace X ∧ Arithmetic X) := by
  by_cases fin : FiniteSpan X
  · obtain ⟨e⟩ := bounded_circle tr h cl fin
    have ar := e.arithmetic circle_arithmetic
    exact Or.inr ⟨⟨e⟩,ar.no_half,fin,compact_of_composition tr h cl fin,ar⟩
  obtain ⟨e⟩ := unbounded_line tr h cl fin
  have hh := line_halves e (still_parallel h (parallel_of_compose h cl))
  exact Or.inl ⟨⟨e⟩,hh,fin,fun a => a.no_half hh⟩

/-- Under the three geometric principles even a bare reading of the two
operations by integers forces a circle. All the observables then follow. -/
theorem reverse_direction [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X) :
    ((∃ n : Rule X ≃ ℤ, Reads n) ↔ Nonempty (Similar X S1)) ∧
    (Nonempty (Similar X S1) ↔ ¬ Halves X) ∧
    (¬ Halves X ↔ FiniteSpan X) ∧ (FiniteSpan X ↔ Arithmetic X) := by
  have c : FiniteSpan X → Nonempty (Similar X S1) := bounded_circle tr h cl
  have a : Nonempty (Similar X S1) → Arithmetic X :=
    fun ⟨e⟩ => e.arithmetic circle_arithmetic
  have b := finite_of_no_half tr h cl
  refine ⟨⟨fun ⟨_,hn⟩ => c (b (arithmetic_indivisible hn)),?_⟩,
    ⟨fun e => (a e).no_half,fun nh => c (b nh)⟩,
    ⟨b,fun f => (a (c f)).no_half⟩,
    ⟨fun f => a (c f),fun t => b t.no_half⟩⟩
  intro e
  obtain ⟨n,t,_⟩ := a e
  exact ⟨n,t.1⟩

theorem unique_up_to_scale [Nontrivial X] [Nontrivial Y]
    (tx : Travel X) (hx : Reach X) (cx : Compose X) (nx : ¬ Halves X)
    (ty : Travel Y) (hy : Reach Y) (cy : Compose Y) (ny : ¬ Halves Y) :
    Nonempty (Similar X Y) := by
  obtain ⟨f⟩ := (reverse_direction tx hx cx).2.1.mpr nx
  obtain ⟨g⟩ := (reverse_direction ty hy cy).2.1.mpr ny
  refine ⟨⟨f.toHomeomorph.trans g.toHomeomorph.symm,f.unit / g.unit,
    div_pos f.pos g.pos,?_⟩⟩
  intro x y
  have eq := g.factor (g.toHomeomorph.symm (f.toHomeomorph x))
    (g.toHomeomorph.symm (f.toHomeomorph y))
  rw [g.toHomeomorph.apply_symm_apply,g.toHomeomorph.apply_symm_apply,f.factor,
    eq_div_iff g.pos.ne',div_mul_eq_mul_div] at eq
  rw [div_div_eq_mul_div]
  exact eq.symm

#print axioms circle_realizes
#print axioms circle_arithmetic
#print axioms Similar.arithmetic
#print axioms finite_of_no_half
#print axioms dichotomy
#print axioms reverse_direction
#print axioms unique_up_to_scale
end Motion
