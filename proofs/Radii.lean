import Stops

/-! The two observed distances to a pole and a middle marker suffice. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a z : X} {D ε : ℝ}

def dial (a z : X) (D : ℝ) (x : X) : S1 :=
  if dist x z ≤ D/2 then circleMk (dist x a / (2*D))
  else circleMk (-(dist x a / (2*D)))

lemma round_sum (s D : ℝ) : min s (2*D-s) = D-|s-D| := by
  rcases le_total s D with e|e
  · rw [min_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr e)]; ring
  rw [min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr e)]; ring

variable (g : Bearings a D ε)
include g

lemma Bearings.near (h : dist z a = D/2) {x y : X}
    (u : dist x z ≤ D/2) (v : dist y z ≤ D/2) :
    dist x y ≤ |dist x a - dist y a| + 10*ε := by
  obtain ⟨w,p⟩ := g.partner z
  have t := p a
  rw [dist_comm a z,dist_comm a w,h] at t
  apply g.together x y w
  · rw [abs_le]; constructor <;> linarith [t.1,t.2]
  · linarith [(p x).1]
  linarith [(p y).1]

theorem Bearings.opposed (h : dist z a = D/2) {x y : X}
    (u : dist x z ≤ D/2) (v : D/2 ≤ dist y z) :
    |dist x y - min (dist x a + dist y a) (2*D-(dist x a + dist y a))| ≤ 12*ε := by
  have he := g.slack
  obtain ⟨b,_,lo⟩ := g.far a
  obtain ⟨x',p⟩ := g.partner x
  have rz := (p z).1
  rw [dist_comm z x,dist_comm z x'] at rz
  have close := g.together x' y z (by rw [h,sub_self,abs_zero];exact he)
    (by linarith) (by linarith)
  have ra := p a
  rw [dist_comm a x,dist_comm a x'] at ra
  have lb := (p y).1
  rw [dist_comm y x,dist_comm y x'] at lb
  have sub : |dist x' a - dist y a| ≤ |dist x a + dist y a - D| + ε := by
    rw [abs_le]
    constructor <;> linarith [ra.1,ra.2,le_abs_self (dist x a+dist y a-D),
      neg_le_abs (dist x a+dist y a-D)]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm]
    apply le_min
    · linarith [dist_triangle_right x y a]
    linarith [lo x,lo y,dist_triangle_right x y b]
  rw [round_sum]
  linarith

lemma Bearings.radius (x : X) : dist x a/(2*D) ∈ Icc (0:ℝ) (1/2) := by
  have p := g.pos
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2*D)).mpr (by linarith [g.bound x a])⟩

lemma Bearings.same_arc {x y : X} (e : dist x y ≤ |dist x a - dist y a| + 10*ε)
    {r s : ℝ} (eq : |r-s| = |dist x a/(2*D) - dist y a/(2*D)|) :
    |dist x y - 2*D*dist (circleMk r) (circleMk s)| ≤ 12*ε := by
  have p := g.pos
  have ux := g.radius x
  have uy := g.radius y
  have l : |r-s| ≤ 1/2 := by
    rw [eq,abs_le]
    constructor <;> linarith [ux.1,ux.2,uy.1,uy.2]
  rw [short _ _ l,eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*D),
    mul_div_cancel₀ _ (by positivity : 2*D ≠ 0),abs_le]
  constructor <;> linarith [abs_dist_sub_le x y a,g.slack]

lemma Bearings.opposite_arc (h : dist z a = D/2) {x y : X}
    (u : dist x z ≤ D/2) (v : D/2 < dist y z) :
    |dist x y - 2*D*dist (dial a z D x) (dial a z D y)| ≤ 12*ε := by
  have p := g.pos
  rw [dial,dial,ite_eq_left u,ite_eq_right v.not_ge,across (g.radius x) (g.radius y),
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*D),mul_sub,mul_one,mul_add,
    mul_div_cancel₀ _ (by positivity : 2*D ≠ 0),mul_div_cancel₀ _ (by positivity : 2*D ≠ 0)]
  exact g.opposed h u v.le

/-- An explicit map with uniform additive distortion. Connectedness is
unnecessary once a middle marker is available. -/
theorem Bearings.distortion (h : dist z a = D/2) (x y : X) :
    |dist x y - 2*D*dist (dial a z D x) (dial a z D y)| ≤ 12*ε := by
  rcases le_or_gt (dist x z) (D/2) with u|u <;>
    rcases le_or_gt (dist y z) (D/2) with v|v
  · rw [dial,dial,ite_eq_left u,ite_eq_left v]
    exact g.same_arc (g.near h u v) rfl
  · exact g.opposite_arc h u v
  · rw [dist_comm,dist_comm (dial _ _ _ x)]
    exact g.opposite_arc h v u
  rw [dial,dial,ite_eq_right u.not_ge,ite_eq_right v.not_ge]
  apply g.same_arc (g.together x y z (by rw [h,sub_self,abs_zero];exact g.slack)
    (by linarith [g.slack]) (by linarith [g.slack]))
  rw [neg_sub_neg,abs_sub_comm]

#print axioms Bearings.opposed
#print axioms Bearings.distortion
end Motion
