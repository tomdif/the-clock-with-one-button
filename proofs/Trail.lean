import Synthesis

/-! Replace connectedness by a check on a finite list of readings. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X} {D ε : ℝ}

def Trail (ε : ℝ) (a b : X) : Prop :=
  ∃ (p : ℕ → X) (n : ℕ), p 0 = a ∧ p n = b ∧ ∀ i < n, dist (p i) (p (i+1)) ≤ ε

def SampleTest (X : Type*) [MetricSpace X] (D ε : ℝ) : Prop :=
  Stops X D ε ∧ ∃ a b : X, D-ε ≤ dist a b ∧ Trail ε a b

theorem trail_marker (g : Trail ε a b) (p : 0 < D) (s : 2*ε ≤ D) (far : D-ε ≤ dist a b) :
    ∃ z : X, D/2 ≤ dist z a ∧ dist z a ≤ D/2+ε := by
  obtain ⟨u,n,l,r,e⟩ := g
  have ever : ∃ i : ℕ, i ≤ n ∧ D/2 ≤ dist (u i) a :=
    ⟨n,le_rfl,by rw [r,dist_comm]; linarith⟩
  classical
  let k := Nat.find ever
  obtain ⟨kn,t⟩ := Nat.find_spec ever
  change k ≤ n at kn
  change D/2 ≤ dist (u k) a at t
  have nz : k ≠ 0 := by
    intro h
    rw [h,l,dist_self] at t
    linarith
  have low : dist (u (k-1)) a < D/2 := by
    by_contra! fail
    have w : k ≤ k-1 := Nat.find_min' ever (And.intro (by omega : k-1 ≤ n) fail)
    omega
  have edge := e (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),dist_comm] at edge
  exact ⟨u k,t,by linarith [dist_triangle (u k) (u (k-1)) a]⟩

lemma trail_mid (g : Trail ε a b) (t : X → ℝ) (pos : 0 ≤ ε)
    (near : ∀ x y, |t x-t y| ≤ dist x y + 12*ε)
    (mid : |t a + t b - D| ≤ 13*ε) : ∃ z, |t z-D/2| ≤ 7*ε := by
  by_contra! away
  have gap (u : X) : t u < D/2 - 7*ε ∨ D/2 + 7*ε < t u := by
    have h := away u
    rcases le_total (t u) (D/2) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at h
      left;linarith
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
    right;linarith
  obtain ⟨u,n,l,r,e⟩ := g
  have same (i : ℕ) (hi : i ≤ n) : t (u i) < D/2 ↔ t a < D/2 := by
    induction i with
    | zero => rw [l]
    | succ j ih =>
      rw [← ih (by omega)]
      obtain ⟨low,high⟩ := abs_le.mp (near (u j) (u (j+1)))
      have close := e j hi
      rcases gap (u j) with x|x <;> rcases gap (u (j+1)) with y|y <;>
        constructor <;> intro h <;> linarith
  have h := same n le_rfl
  rw [r] at h
  obtain ⟨x,y⟩ := abs_le.mp mid
  rcases gap a with i|i <;> rcases gap b with j|j
  · linarith
  · linarith [h.mpr (by linarith)]
  · linarith [h.mp (by linarith)]
  linarith

theorem trail_image (g : Bearings a D ε) (far : D-ε ≤ dist a b) (tr : Trail ε a b)
    (f : X → S1) (fit : ∀ x y, |dist x y - 2*D*dist (f x) (f y)| ≤ 12*ε)
    (w : S1) : ∃ x, 2*D*dist (f x) w ≤ 20*ε := by
  let v := circleMk (1/4)+w
  let t := fun x => 2*D*dist (f x) v
  have p := g.pos
  have sc : 0 < 2*D := by positivity
  have lip (x y : X) : |t x-t y| ≤ dist x y + 12*ε := by
    unfold t
    rw [← mul_sub,abs_mul,abs_of_pos sc]
    linarith [mul_le_mul_of_nonneg_left (abs_dist_sub_le (f x) (f y) v) sc.le,
      (abs_le.mp (fit x y)).1]
  have mid : |t a + t b - D| ≤ 13*ε := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [diam_image f fit a b far,
      mul_le_mul_of_nonneg_left (perimeter_bound (f a) (f b) v) sc.le,
      mul_le_mul_of_nonneg_left (dist_triangle_right (f a) (f b) v) sc.le]
  obtain ⟨x,h⟩ := trail_mid tr t g.slack lip mid
  obtain ⟨u,side,eq⟩ := quarter_choice w (f x)
  have close : 2*D*dist (f x) u ≤ 7*ε := by
    rw [eq,← abs_of_pos sc,← abs_mul,mul_sub,show 2*D*(1/4) = D/2 by ring]
    exact h
  rcases side with rfl|e
  · exact ⟨x,by linarith [g.slack]⟩
  obtain ⟨y,fy,_⟩ := g.far x
  have pr := perimeter_bound u w (f y)
  rw [e,dist_comm w] at pr
  exact ⟨y,by linarith [diam_image f fit x y fy,
    mul_le_mul_of_nonneg_left pr sc.le,
    mul_le_mul_of_nonneg_left (dist_triangle (f x) u (f y)) sc.le]⟩

#print axioms trail_marker
#print axioms trail_image
end Motion
