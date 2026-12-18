import ExactFit

/-! A metric interval with any chosen initial point can contain the entire
space. Under this principle a pair requiring distinct directions is forced,
and the absence of any such triple at one origin suffices. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X}

def EndPair (a b : X) : Prop := ∀ x, dist x a + dist x b = dist a b

def Opposites (X : Type*) [MetricSpace X] := ∀ a : X, ∃ b, EndPair a b

/-- Either order of visiting two destinations adds distance. -/
def Apart (a x y : X) : Prop := |dist x a - dist y a| < dist x y

def NoThree (a : X) : Prop := ∀ x y z, ¬ (Apart a x y ∧ Apart a x z ∧ Apart a y z)

lemma EndPair.bound (h : EndPair a b) (x y : X) : dist x y ≤ dist a b := by
  linarith [h x,h y,dist_triangle_right x y a,dist_triangle_right x y b]

lemma EndPair.pos [Nontrivial X] (h : EndPair a b) : 0 < dist a b := by
  obtain ⟨x,y,n⟩ := exists_pair_ne X
  exact (dist_pos.mpr n).trans_le (h.bound x y)

theorem end_equal {u v : X} (h : EndPair a b) (r : EndPair u v) :
    dist a b = dist u v := le_antisymm (r.bound _ _) (h.bound _ _)

theorem two_necessary [Nontrivial X] [PreconnectedSpace X] (op : Opposites X) (a : X) :
    ∃ x y, Apart a x y ∧ dist x a = dist y a ∧ EndPair x y := by
  obtain ⟨b,h⟩ := op a
  obtain ⟨x,hx⟩ := intermediate_value_univ a b (f:=fun x => dist x a)
    (continuous_id.dist continuous_const) (show dist a b/2 ∈ Icc (dist a a) (dist b a)
      from by rw [dist_self,dist_comm b a]; constructor <;> linarith [h.pos])
  change dist x a = dist a b/2 at hx
  obtain ⟨y,u⟩ := op x
  have ha := u a
  rw [dist_comm a x,dist_comm a y,end_equal u h] at ha
  have same : dist x a = dist y a := by linarith
  exact ⟨x,y,by rw [Apart,same,sub_self,abs_zero]; exact u.pos,same,u⟩

theorem minimum_forces_circle [Nontrivial X] [PreconnectedSpace X]
    (op : Opposites X) (m : NoThree a) : Nonempty (Similar X S1) ∧ Arithmetic X := by
  obtain ⟨b,h⟩ := op a
  have g : Bearings a (dist a b) 0 := by
    refine ⟨h.pos,le_rfl,h.bound,?_,?_⟩
    · intro x
      obtain ⟨y,u⟩ := op x
      refine ⟨y,by rw [sub_zero,end_equal u h],fun z => ?_⟩
      rw [u z,end_equal u h,add_zero]
    intro x y z
    simp only [mul_zero,add_zero]
    by_contra! bad
    exact m x y z bad
  obtain ⟨⟨e,_⟩,ar⟩ := exact_bearings g
  exact ⟨⟨e⟩,ar⟩

/-- An equivalent version phrased using the cost of two intermediate stops. -/
def NoDetour (X : Type*) [MetricSpace X] : Prop :=
  ∀ a : X, ∃ b : X, ∀ x y z : X, ViaTwo a b x y (dist a b) ∨
    ViaTwo a b x z (dist a b) ∨ ViaTwo a b y z (dist a b)

theorem consequence_of_stops (t : NoDetour X) :
    Opposites X ∧ ∀ a : X, NoThree a := by
  constructor
  · intro a
    obtain ⟨b,l⟩ := t a
    refine ⟨b,fun x => le_antisymm ?_ (dist_triangle_left a b x)⟩
    have h : ViaTwo a b x x (dist a b) := by simpa only [or_self] using l x x x
    rw [dist_comm x a]
    simpa [ViaTwo] using h
  intro a x y z bad
  obtain ⟨b,l⟩ := t a
  have fail (s t : X) (u : Apart a s t) (w : ViaTwo a b s t (dist a b)) : False := by
    have le := via_radial (D:=dist a b) (ε:=0) (by simp : dist a b - 0 ≤ dist a b)
      (by simpa using w : ViaTwo a b s t (dist a b+0))
    exact u.not_ge (by simpa using le)
  rcases l x y z with h|h|h
  · exact fail _ _ bad.1 h
  · exact fail _ _ bad.2.1 h
  exact fail _ _ bad.2.2 h

#print axioms end_equal
#print axioms two_necessary
#print axioms minimum_forces_circle
#print axioms consequence_of_stops
end Motion
