import Quarter

/-! The five-location test gives a uniformly accurate fit to the full circle. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a : X} {D ε : ℝ}

lemma diam_image (f : X → S1) (fit : ∀ x y, |dist x y - 2*D*dist (f x) (f y)| ≤ 12*ε)
    (x y : X) (far : D-ε ≤ dist x y) : D-13*ε ≤ 2*D*dist (f x) (f y) := by
  linarith [(abs_le.mp (fit x y)).2]

theorem full_image [PreconnectedSpace X] (g : Bearings a D ε)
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
  obtain ⟨b,far,_⟩ := g.far a
  have mid : |t a + t b - D| ≤ 13*ε := by
    unfold t
    rw [abs_le]
    constructor <;> linarith [diam_image f fit a b far,
      mul_le_mul_of_nonneg_left (perimeter_bound (f a) (f b) v) sc.le,
      mul_le_mul_of_nonneg_left (dist_triangle_right (f a) (f b) v) sc.le]
  obtain ⟨x,h⟩ := approximate_middle t g.slack lip a b mid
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

theorem five_point_stability [ConnectedSpace X] (s : Stops X D ε) (p : 0 < D)
    (q : 0 ≤ ε) (small : 2*ε ≤ D) :
    ∃ a z : X, (∀ x y, |dist x y - 2*D*dist (dial a z D x) (dial a z D y)| ≤ 12*ε) ∧
    ∀ w : S1, ∃ x, 2*D*dist (dial a z D x) w ≤ 20*ε := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have g := stops_bearings s p q a
  obtain ⟨z,hz⟩ := g.middle small
  exact ⟨a,z,g.distortion hz,full_image g _ (g.distortion hz)⟩

#print axioms full_image
#print axioms five_point_stability
end Motion
