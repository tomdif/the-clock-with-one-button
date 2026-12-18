import Trail

/-! Pointwise testing and a global correspondence of controlled distortion. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {D ε : ℝ}

def MatchCircle (X : Type*) [MetricSpace X] (D ε : ℝ) : Prop :=
  ∃ R : X → S1 → Prop, (∀ x, ∃ t, R x t) ∧ (∀ t, ∃ x, R x t) ∧
    ∀ x y t u, R x t → R y u → |dist x y - 2*D*dist t u| ≤ ε

/-- Choosing the first reading beyond halfway makes its doubled distance
an upper bound on the old diameter, and costs at most two more error units. -/
theorem sample_dial (s : SampleTest X D ε) (p : 0 < D) (q : 0 ≤ ε) (small : 2*ε ≤ D) :
    ∃ B, D ≤ B ∧ B ≤ D+2*ε ∧ ∃ a z : X,
      (∀ x y, |dist x y - 2*B*dist (dial a z B x) (dial a z B y)| ≤ 36*ε) ∧
      ∀ w : S1, ∃ x, 2*B*dist (dial a z B x) w ≤ 60*ε := by
  obtain ⟨st,a,b,far,tr⟩ := s
  have g := stops_bearings st p q a
  obtain ⟨z,l,h⟩ := trail_marker tr p small far
  let B := 2*dist z a
  have lo : D ≤ B := by unfold B;linarith
  have hi : B ≤ D+2*ε := by unfold B;linarith
  have g' : Bearings a B (3*ε) := by
    refine ⟨p.trans_le lo,by positivity,fun x y => (g.bound x y).trans lo,?_,?_⟩
    · intro x
      obtain ⟨y,near,bnd⟩ := g.far x
      exact ⟨y,by linarith,fun t => by linarith [bnd t]⟩
    intro x y w
    rcases g.narrow x y w with j|j|j
    · left;linarith
    · right;left;linarith
    right;right;linarith
  have f := g'.distortion (z:=z) (by unfold B;ring)
  have tr' : Trail (3*ε) a b := by
    obtain ⟨u,n,start,finish,e⟩ := tr
    exact ⟨u,n,start,finish,fun i hi => by linarith [e i hi]⟩
  refine ⟨B,lo,hi,a,z,fun x y => by linarith [f x y],?_⟩
  intro w
  obtain ⟨x,hx⟩ := trail_image g' (b:=b) (by linarith) tr' _ f w
  exact ⟨x,by linarith⟩

theorem sample_certificate (s : SampleTest X D ε) (p : 0 < D) (q : 0 ≤ ε) (small : 2*ε ≤ D) :
    ∃ B, D ≤ B ∧ B ≤ D+2*ε ∧ MatchCircle X B (156*ε) := by
  obtain ⟨B,l,h,a,z,fit,cover⟩ := sample_dial s p q small
  let f := dial a z B
  have pb : 0 ≤ 2*B := by linarith
  refine ⟨B,l,h,fun x t => 2*B*dist (f x) t ≤ 60*ε,
    fun x => ⟨f x,by change 2*B*dist (f x) (f x) ≤ 60*ε; rw [dist_self,mul_zero]; positivity⟩,cover,?_⟩
  intro x y t u xt yu
  have le : |dist x y - 2*B*dist (f x) (f y)| ≤ 36*ε := fit x y
  obtain ⟨bot,top⟩ := abs_le.mp le
  have lb := dist_triangle4_left (f x) (f y) t u
  have ub := dist_triangle4_right (f x) (f y) t u
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left lb pb,mul_le_mul_of_nonneg_left ub pb]

#print axioms sample_dial
#print axioms sample_certificate
end Motion
