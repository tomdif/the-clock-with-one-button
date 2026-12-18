import Explorer

/-! A finite round trip with nearly minimal cost. Points of the trip can
repeat and its two halves need not be geodesics. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X} {ε : ℝ}

structure Lap (a b : X) (ε : ℝ) where
  m : ℕ
  pos : 0 < m
  p : ℕ → X
  start : p 0 = a
  loop : ∀ i, p (i + 2*m) = p i
  step : ℝ
  small : step ≤ ε
  edge : ∀ i, dist (p i) (p (i+1)) ≤ step
  budget : (m:ℝ)*step ≤ dist a b + ε
  opposite : ∀ i, dist (p i) (p (i+m)) = dist (p 0) (p m)
  visits : ∃ i ≤ 2*m, dist (p i) b ≤ ε

def Trials (a b : X) := ∀ ε : ℝ, 0 < ε → ∀ S : Finset X, ∃ t : Lap a b ε,
  ∀ x ∈ S, ∃ i ≤ 2*t.m, dist (t.p i) x ≤ ε

variable (t : Lap a b ε)

lemma Lap.back (i : ℕ) : t.p (i+t.m+t.m) = t.p i := by
  rw [add_assoc,← two_mul,t.loop]

lemma Lap.span (i j : ℕ) (h : i ≤ j) : dist (t.p i) (t.p j) ≤ ((j:ℝ)-i)*t.step :=
  chain_span t.p t.edge i j h

lemma Lap.lower (t : Lap a b ε) : dist a b - ε ≤ (t.m:ℝ)*t.step ∧
    dist a b - 3*ε ≤ dist (t.p 0) (t.p t.m) := by
  obtain ⟨i,hi,e⟩ := t.visits
  have hit : dist a b ≤ dist (t.p 0) (t.p i) + ε := by
    rw [t.start]
    exact (dist_triangle _ (t.p i) _).trans (add_le_add_right e _)
  have back : t.p (2*t.m) = t.p 0 := by simpa using t.loop 0
  have bound : 2*dist (t.p 0) (t.p i) ≤ (t.m:ℝ)*t.step + dist (t.p 0) (t.p t.m) := by
    rcases le_total i t.m with h|h
    · have f := t.span 0 i (by omega)
      have g := t.span i t.m h
      have l := dist_triangle_right (t.p 0) (t.p i) (t.p t.m)
      rw [Nat.cast_zero] at f
      linarith
    have g := t.span t.m i h
    have f := t.span i (2*t.m) hi
    rw [back,dist_comm,Nat.cast_mul,Nat.cast_ofNat] at f
    linarith [dist_triangle (t.p 0) (t.p t.m) (t.p i)]
  have whole := t.span 0 t.m (by omega)
  rw [Nat.cast_zero] at whole
  constructor <;> linarith [t.budget]

/-- Displacement over any part of a half-period is forced up to 4ε. -/
theorem Lap.ruler (t : Lap a b ε) (i j : ℕ) (h : i ≤ j) (k : j ≤ i+t.m) :
    |dist (t.p i) (t.p j) - (((j:ℝ)-i)/t.m)*dist a b| ≤ 4*ε := by
  have pos : 0 < (t.m:ℝ) := by exact_mod_cast t.pos
  have lo : (0:ℝ) ≤ ε := dist_nonneg.trans ((t.edge 0).trans t.small)
  have l : (i:ℝ) ≤ j := by exact_mod_cast h
  have r : (j:ℝ) ≤ i+t.m := by exact_mod_cast k
  have f := t.span i j h
  have g := t.span j (i+t.m) k
  rw [Nat.cast_add] at g
  have q := dist_triangle (t.p i) (t.p j) (t.p (i+t.m))
  rw [t.opposite] at q
  have lb := t.lower.2
  have A : ((j:ℝ)-i)*t.step ≤ (((j:ℝ)-i)/t.m)*dist a b+ε := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left t.budget (sub_nonneg.mpr l),
      mul_le_mul_of_nonneg_right r lo]
  have B : ((i:ℝ)+t.m-j)*t.step ≤ dist a b-(((j:ℝ)-i)/t.m)*dist a b+ε := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_sub_comm,div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left t.budget (sub_nonneg.mpr r),
      mul_le_mul_of_nonneg_right l lo]
  rw [abs_le]
  constructor <;> linarith

#print axioms Lap.ruler
end Motion
