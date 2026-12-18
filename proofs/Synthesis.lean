import Natural

/-! The complete implication from distances to the two arithmetic operations.
Central maps have no initial continuity or homomorphism requirement. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def Scalar (X : Type*) [MetricSpace X] := {F : Shift X → Shift X // Central F}

def ScalarReads (n : Scalar X ≃ ℤ) : Prop :=
  (∀ F G H : Scalar X, (∀ u, Follows (F.val u) (G.val u) (H.val u)) ↔
    n H = n F + n G) ∧
  (∀ F G H : Scalar X, (∀ u, H.val u = F.val (G.val u)) ↔
    n H = n F * n G)

def scalarEquiv (e : Similar X S1) : Scalar X ≃ Rule X where
  toFun F := ⟨F.val,(central_iff_rule e F.val).mp F.property⟩
  invFun F := ⟨F.val,(central_iff_rule e F.val).mpr F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem scalar_reading (e : Similar X S1) : ∃! n : Scalar X ≃ ℤ, ScalarReads n := by
  obtain ⟨n,h,_⟩ := e.arithmetic circle_arithmetic
  let t := scalarEquiv e
  refine ⟨t.trans n,⟨fun F G H => h.1.1 (t F) (t G) (t H),
    fun F G H => h.1.2 (t F) (t G) (t H)⟩,?_⟩
  intro m hm
  have v : Reads (t.symm.trans m) :=
    ⟨fun F G H => hm.1 (t.symm F) (t.symm G) (t.symm H),
      fun F G H => hm.2 (t.symm F) (t.symm G) (t.symm H)⟩
  have k := unique_label _ _ v h.1
  exact Equiv.ext (fun F => DFunLike.congr_fun k (t F))

theorem circle_test [Nontrivial X] [PreconnectedSpace X] :
    (Opposites X ∧ ∃ a : X, NoThree a) ↔ Nonempty (Similar X S1) := by
  constructor
  · rintro ⟨op,a,h⟩
    exact (minimum_forces_circle op h).1
  rintro ⟨e⟩
  obtain ⟨op,h⟩ := consequence_of_stops e.no_detour
  obtain ⟨a,_,_⟩ := exists_pair_ne X
  exact ⟨op,a,h a⟩

theorem stops_test [Nontrivial X] [PreconnectedSpace X] :
    NoDetour X ↔ Nonempty (Similar X S1) := by
  constructor
  · intro t
    obtain ⟨op,h⟩ := consequence_of_stops t
    obtain ⟨a,_,_⟩ := exists_pair_ne X
    exact (minimum_forces_circle op (h a)).1
  rintro ⟨e⟩
  exact e.no_detour

theorem minimum_unique [Nontrivial X] [PreconnectedSpace X] [Nontrivial Y] [PreconnectedSpace Y]
    (hx : Opposites X ∧ ∃ a : X, NoThree a) (hy : Opposites Y ∧ ∃ b : Y, NoThree b) :
    Nonempty (Similar X Y) := by
  obtain ⟨f⟩ := circle_test.mp hx
  obtain ⟨g⟩ := circle_test.mp hy
  refine ⟨⟨f.toHomeomorph.trans g.toHomeomorph.symm,f.unit / g.unit,
    div_pos f.pos g.pos,?_⟩⟩
  intro x y
  have eq := g.factor (g.toHomeomorph.symm (f.toHomeomorph x))
    (g.toHomeomorph.symm (f.toHomeomorph y))
  rw [g.toHomeomorph.apply_symm_apply,g.toHomeomorph.apply_symm_apply,f.factor,
    eq_div_iff g.pos.ne',div_mul_eq_mul_div] at eq
  rw [div_div_eq_mul_div]
  exact eq.symm

theorem geometry_and_integers [Nontrivial X] [PreconnectedSpace X]
    (op : Opposites X) (m : ∃ a : X, NoThree a) :
    Nonempty (Similar X S1) ∧
    (∀ a : X, NoThree a ∧ ∃ x y, Apart a x y) ∧
    (∀ F : Shift X → Shift X, Central F ↔ Continuous F ∧ Respects F) ∧
    (∃! n : Scalar X ≃ ℤ, ScalarReads n) ∧ Arithmetic X := by
  obtain ⟨e⟩ := circle_test.mp ⟨op,m⟩
  refine ⟨⟨e⟩,?_,central_iff_rule e,scalar_reading e,e.arithmetic circle_arithmetic⟩
  intro a
  obtain ⟨x,y,h,_⟩ := two_necessary op a
  exact ⟨(consequence_of_stops e.no_detour).2 a,x,y,h⟩

#print axioms scalar_reading
#print axioms circle_test
#print axioms stops_test
#print axioms minimum_unique
#print axioms geometry_and_integers
end Motion
