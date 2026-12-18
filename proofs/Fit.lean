import Lap

/-! Finite readings in a nearly shortest circuit have a common circular scale. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X} {ε : ℝ}

def mark (m i : ℕ) := circleMk ((i:ℝ)/(2*m))

lemma mark_wrap {m : ℕ} (h : 0 < m) (i : ℕ) : mark m (i+2*m) = mark m i := by
  have hp : (0:ℝ) < m := by exact_mod_cast h
  rw [mark,mark,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,div_self (by positivity),
    map_add,circleMk_one,add_zero]

lemma mark_gap {m i j : ℕ} (hp : 0 < m) (h : i ≤ j) (k : j ≤ i+m) :
    dist (mark m i) (mark m j) = ((j:ℝ)-i)/(2*m) := by
  have pos : (0:ℝ) < m := by exact_mod_cast hp
  have l : (i:ℝ) ≤ j := by exact_mod_cast h
  have r : (j:ℝ) ≤ i+m := by exact_mod_cast k
  have g : |(j:ℝ)/(2*m)-i/(2*m)| = ((j:ℝ)-i)/(2*m) := by
    rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr l) (by positivity))]
  rw [dist_comm,mark,mark]
  apply (short _ _ ?_).trans g
  rw [g,div_le_iff₀ (by positivity)]
  linarith

lemma Lap.short_fit (t : Lap a b ε) {i j : ℕ} (h : i ≤ j) (k : j ≤ i+t.m) :
    |dist (t.p i) (t.p j) - 2*dist a b*dist (mark t.m i) (mark t.m j)| ≤ 4*ε := by
  rw [mark_gap t.pos h k]
  have hp : (0:ℝ) < t.m := by exact_mod_cast t.pos
  have eq : 2*dist a b*(((j:ℝ)-i)/(2*t.m)) = (((j:ℝ)-i)/t.m)*dist a b := by
    field_simp
  rw [eq]
  exact t.ruler _ _ h k

theorem Lap.fit (t : Lap a b ε) {i j : ℕ} (hi : i ≤ 2*t.m) (hj : j ≤ 2*t.m) :
    |dist (t.p i) (t.p j) - 2*dist a b*dist (mark t.m i) (mark t.m j)| ≤ 4*ε := by
  have ordered (u v : ℕ) (hv : v ≤ 2*t.m) (le : u ≤ v) :
      |dist (t.p u) (t.p v) - 2*dist a b*dist (mark t.m u) (mark t.m v)| ≤ 4*ε := by
    by_cases small : v ≤ u+t.m
    · exact t.short_fit le small
    have bound := t.short_fit (i:=v) (j:=u+2*t.m) (by omega) (by omega)
    rwa [t.loop,mark_wrap t.pos,dist_comm,dist_comm (mark t.m v)] at bound
  rcases le_total i j with l|l
  · exact ordered _ _ hj l
  rw [dist_comm,dist_comm (mark t.m i)]
  exact ordered _ _ hi l

def Fit (a b : X) (S : Finset X) (r : ℝ) (f : X → S1) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |dist x y - 2*dist a b*dist (f x) (f y)| ≤ r

theorem fit_sample (h : Trials a b) (S : Finset X) (r : ℝ) (pr : 0 < r) :
    ∃ f, Fit a b S r f := by
  classical
  obtain ⟨t,net⟩ := h (r/6) (by linarith) S
  choose k bound hit using net
  let f := fun x => if hx : x ∈ S then mark t.m (k x hx) else 0
  refine ⟨f,?_⟩
  intro x hx y hy
  dsimp only [f]
  rw [dite_eq_left hx,dite_eq_left hy,abs_le]
  have d := abs_le.mp (t.fit (bound x hx) (bound y hy))
  have l := dist_triangle4_left (t.p (k x hx)) (t.p (k y hy)) x y
  have u := dist_triangle4_right (t.p (k x hx)) (t.p (k y hy)) x y
  constructor <;> linarith [hit x hx,hit y hy,d.1,d.2]

#print axioms Lap.fit
#print axioms fit_sample
end Motion
