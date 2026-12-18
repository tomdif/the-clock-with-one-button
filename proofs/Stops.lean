import Criterion

/-! A measurement involving at most five locations, with additive slack.
No paths, continuity, group operations or arithmetic enter this definition. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {D ε : ℝ}

def ViaTwo (a b x y : X) (B : ℝ) : Prop :=
  dist a x + dist x y + dist y b ≤ B ∨ dist a y + dist y x + dist x b ≤ B

def Stops (X : Type*) [MetricSpace X] (D ε : ℝ) : Prop :=
  (∀ x y : X, dist x y ≤ D) ∧ ∀ a : X, ∃ b : X, D-ε ≤ dist a b ∧
    ∀ x y z : X, ViaTwo a b x y (D+ε) ∨ ViaTwo a b x z (D+ε) ∨ ViaTwo a b y z (D+ε)

/-- The antipodal estimate needs all base points. The three-way comparison
only needs to be made at one base point. -/
structure Bearings (a : X) (D ε : ℝ) : Prop where
  pos : 0 < D
  slack : 0 ≤ ε
  bound : ∀ x y : X, dist x y ≤ D
  far : ∀ x : X, ∃ y : X, D-ε ≤ dist x y ∧ ∀ u, dist u x + dist u y ≤ D+ε
  narrow : ∀ x y z : X,
    dist x y ≤ |dist x a - dist y a| + 2*ε ∨
    dist x z ≤ |dist x a - dist z a| + 2*ε ∨
    dist y z ≤ |dist y a - dist z a| + 2*ε

lemma via_radial {a b x y : X} (far : D-ε ≤ dist a b) (p : ViaTwo a b x y (D+ε)) :
    dist x y ≤ |dist x a - dist y a| + 2*ε := by
  have ax := dist_triangle a x b
  have ay := dist_triangle a y b
  rw [dist_comm x a,dist_comm y a]
  rcases p with p|p
  · linarith [neg_le_abs (dist a x - dist a y)]
  rw [dist_comm y x] at p
  linarith [le_abs_self (dist a x - dist a y)]

theorem stops_bearings (s : Stops X D ε) (p : 0 < D) (q : 0 ≤ ε) (a : X) :
    Bearings a D ε := by
  refine ⟨p,q,s.1,?_,?_⟩
  · intro x
    obtain ⟨y,h,r⟩ := s.2 x
    refine ⟨y,h,?_⟩
    intro u
    have l : ViaTwo x y u u (D+ε) := by simpa only [or_self] using r u u u
    rw [dist_comm u x]
    simpa [ViaTwo] using l
  obtain ⟨b,h,r⟩ := s.2 a
  intro x y z
  exact (r x y z).imp (via_radial h) (Or.imp (via_radial h) (via_radial h))

variable {a : X} (g : Bearings a D ε)
include g

lemma Bearings.partner (x : X) :
    ∃ y, ∀ u : X, D-ε ≤ dist u x + dist u y ∧ dist u x + dist u y ≤ D+ε := by
  obtain ⟨y,hy,b⟩ := g.far x
  exact ⟨y,fun u => ⟨hy.trans (dist_triangle_left x y u),b u⟩⟩

theorem Bearings.middle [PreconnectedSpace X] (h : 2*ε ≤ D) :
    ∃ z : X, dist z a = D/2 := by
  obtain ⟨b,far,_⟩ := g.far a
  rw [dist_comm] at far
  exact intermediate_value_univ a b (f:=fun x => dist x a)
    (continuous_id.dist continuous_const)
    (by change D/2 ∈ Icc (dist a a) (dist b a); rw [dist_self]; constructor <;> linarith [g.pos])

/-- A point close to either pole has nearly radial distances to every point. -/
lemma Bearings.polar (x y : X) (h : dist x a ≤ 4*ε ∨ D - dist x a ≤ 4*ε) :
    dist x y ≤ |dist x a - dist y a| + 10*ε := by
  rcases h with h|h
  · linarith [dist_triangle_right x y a,neg_le_abs (dist x a - dist y a),g.slack]
  obtain ⟨b,_,bound⟩ := g.far a
  linarith [dist_triangle_right x y b,le_abs_self (dist x a - dist y a),bound x,bound y]

/-- Two points far from the same middle marker have nearly radial distances. -/
theorem Bearings.together (x y m : X) (med : |dist m a - D/2| ≤ ε)
    (u : D/2 - ε ≤ dist x m) (v : D/2 - ε ≤ dist y m) :
    dist x y ≤ |dist x a - dist y a| + 10*ε := by
  have pole (t : X) (l : D/2-ε ≤ dist t m)
      (r : dist t m ≤ |dist t a - dist m a| + 2*ε) :
      dist t a ≤ 4*ε ∨ D - dist t a ≤ 4*ε := by
    obtain ⟨ml,mr⟩ := abs_le.mp med
    rcases le_total (dist t a) (dist m a) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at r
      left; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at r
    right; linarith
  rcases g.narrow x y m with h|h|h
  · linarith [g.slack]
  · exact g.polar x y (pole x u h)
  rw [dist_comm,abs_sub_comm]
  exact g.polar y x (pole y v h)

#print axioms stops_bearings
#print axioms Bearings.middle
#print axioms Bearings.together
end Motion
