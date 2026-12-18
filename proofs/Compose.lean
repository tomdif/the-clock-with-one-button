import ShiftLaw

/-! The composition principle alone, with reachability, makes the distance
between two moves independent of the starting point. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

def Compose (X : Type*) [MetricSpace X] : Prop :=
  ∀ u v : Shift X, ∃ w, Follows u v w

def Parallel (X : Type*) [MetricSpace X] : Prop :=
  ∀ u v : Shift X, ∀ x y, dist (u.val x) (v.val x) = dist (u.val y) (v.val y)

lemma shift_fix (u : Shift X) {x : X} (h : u.val x = x) (y : X) : u.val y = y := by
  apply dist_eq_zero.mp
  rw [u.property.2 y x,h,dist_self]

/-- A return at one point is a return everywhere. -/
theorem reverses (cl : Compose X) (u v : Shift X) {x : X} (ret : u.val (v.val x) = x)
    (y : X) : u.val (v.val y) = y := by
  obtain ⟨w,h⟩ := cl u v
  exact (h y).symm.trans (shift_fix w ((h x).trans ret) y)

theorem parallel_of_compose (h : Reach X) (cl : Compose X) : Parallel X := by
  intro u v x y
  let w := slide h (v.val x) x
  have ret : w.val (v.val x) = x := slide_to _ _ _
  obtain ⟨p,k⟩ := cl u w
  have d := p.property.2 (v.val x) (v.val y)
  rwa [k,k,ret,reverses cl w v ret y] at d

lemma move_point (p : Parallel X) (u v : Shift X) {a : X} (e : u.val a = v.val a) (x : X) :
    u.val x = v.val x := by
  apply dist_eq_zero.mp
  rw [p _ _ x a,e,dist_self]

/-- Changing the observation point is an isometry, even before we know
whether the shifts themselves preserve distances. -/
theorem read_at (h : Reach X) (p : Parallel X) (a z : X) :
    ∃ e : X ≃ᵢ X, e a = z ∧ ∀ x, e x = (slide h a x).val z := by
  let f := fun x => (slide h a x).val z
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    unfold f
    rw [p _ _ z a,slide_to,slide_to]
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨v,hv⟩ := h z y
    exact ⟨v.val a, (move_point p _ v (slide_to h a _) z).trans hv⟩
  exact ⟨⟨Equiv.ofBijective f ⟨iso.injective,onto⟩,iso⟩,
    shift_fix _ (slide_to h a a) z, fun _ => rfl⟩

lemma mobile_parallel (h : Reach X) (p : Parallel X) : Mobile X := by
  intro x y
  obtain ⟨e,he,_⟩ := read_at h p x y
  exact ⟨e,he⟩

/-- Evaluate the unique shift carrying y to x, at the reference point a.
This comparison has distance d(x,y) from a. -/
def ratio (h : Reach X) (a x y : X) := (slide h y x).val a

lemma ratio_dist (h : Reach X) (a x y : X) :
    dist (ratio h a x y) a = dist x y := slide_dist _ _ _ _

theorem ratio_cont (h : Reach X) (p : Parallel X) (a : X) :
    Continuous (fun v : X × X => ratio h a v.1 v.2) := by
  apply Metric.continuous_iff.mpr
  intro v ε he
  obtain ⟨δ,hd,step⟩ := Metric.continuous_iff.mp (slide h v.2 v.1).property.1 v.2
    (ε/2) (by linarith)
  refine ⟨min (ε/2) δ,lt_min (by linarith) hd,?_⟩
  intro w hw
  rw [Prod.dist_eq] at hw
  have l := (max_lt_iff.mp (lt_min_iff.mp hw).1).1
  have r := step w.2 (max_lt_iff.mp (lt_min_iff.mp hw).2).2
  dsimp only [ratio]
  rw [p _ _ a w.2, slide_to]
  rw [slide_to] at r
  exact (dist_triangle _ v.1 _).trans_lt (by linarith [dist_comm ((slide h v.2 v.1).val w.2) v.1])

theorem still_parallel (h : Reach X) (p : Parallel X) : Still X := by
  intro a f hf eq
  by_contra ne
  have pos : 0 < dist (f 0) (f 1) := dist_pos.mpr ne
  let g := fun x : X => f (dist x (f 0) / dist (f 0) (f 1))
  have cg : Continuous g := hf.comp ((continuous_id.dist continuous_const).div_const _)
  let U := fun z => (slide h a (g z)).val z
  have cont : Continuous U := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    obtain ⟨δ,hd,l⟩ := Metric.continuous_iff.mp cg x (ε/2) (by linarith)
    obtain ⟨r,hr,q⟩ := Metric.continuous_iff.mp (slide h a (g x)).property.1 x (ε/2) (by linarith)
    refine ⟨min δ r,lt_min hd hr,fun y hy => ?_⟩
    obtain ⟨s,t⟩ := lt_min_iff.mp hy
    apply (dist_triangle _ ((slide h a (g x)).val y) _).trans_lt
    unfold U
    rw [p _ _ y a,slide_to,slide_to]
    linarith [l _ s,q _ t]
  let u : Shift X := ⟨U,cont,fun y z => by unfold U; rw [slide_dist,slide_dist]; exact eq _ _⟩
  have same (x : X) : g x = u.val a := by
    have e : (slide h a (g x)).val x = u.val x := rfl
    exact (slide_to h a (g x)).symm.trans (move_point p _ _ e a)
  have d := (same (f 0)).trans (same (f 1)).symm
  unfold g at d
  rw [dist_self,zero_div,dist_comm (f 1),div_self pos.ne'] at d
  exact ne d

#print axioms reverses
#print axioms parallel_of_compose
#print axioms read_at
#print axioms ratio_cont
#print axioms still_parallel
end Motion
