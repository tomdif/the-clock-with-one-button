import Motions

/-! A shift is any continuous constant-displacement self-map. No closure law,
inverse property, choice of origin or preservation of distances is assumed. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

def Reach (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b : X, ∃ u : Shift X, u.val a = b

def Exchange (X : Type*) [MetricSpace X] : Prop :=
  ∀ u v : Shift X, ∀ x : X, u.val (v.val x) = v.val (u.val x)

def slide (h : Reach X) (a b : X) : Shift X := (h a b).choose

lemma slide_to (h : Reach X) (a b : X) : (slide h a b).val a = b :=
  (h a b).choose_spec

lemma slide_dist (h : Reach X) (a b c : X) :
    dist ((slide h a b).val c) c = dist b a := by
  rw [(slide h a b).property.2 c a, slide_to]

theorem shift_isometry (h : Reach X) (c : Exchange X) (u : Shift X) : Isometry u.val := by
  apply Isometry.of_dist_eq
  intro x y
  nth_rw 1 [← slide_to h y x]
  rw [c u, slide_dist]

/-- Two shifts that agree at a single point agree everywhere. -/
theorem determined (h : Reach X) (c : Exchange X) (u v : Shift X) {x : X}
    (eq : u.val x = v.val x) : u = v := by
  apply Subtype.ext
  funext y
  rw [← slide_to h x y, c u, c v, eq]

theorem mobile_of_exchange (h : Reach X) (c : Exchange X) : Mobile X := by
  intro a b
  obtain ⟨u,hu⟩ := h a b
  have iso := shift_isometry h c u
  have onto : Function.Surjective u.val := by
    intro z
    obtain ⟨v,hv⟩ := h b z
    exact ⟨v.val a, by rw [c,hu,hv]⟩
  exact ⟨⟨Equiv.ofBijective u.val ⟨iso.injective,onto⟩,iso⟩,hu⟩

lemma slide_symm (h : Reach X) (c : Exchange X) (a b x : X) :
    (slide h a b).val x = (slide h a x).val b := by
  have eq := c (slide h a b) (slide h a x) a
  rwa [slide_to,slide_to] at eq

lemma slide_pair (h : Reach X) (c : Exchange X) (a b d x y : X) :
    dist ((slide h a b).val x) ((slide h a d).val y) ≤ dist b d + dist x y := by
  apply (dist_triangle _ ((slide h a d).val x) _).trans
  rw [(shift_isometry h c (slide h a d)).dist_eq,
      slide_symm h c a b, slide_symm h c a d, (shift_isometry h c (slide h a x)).dist_eq]

/-- Every continuous map into a sphere is constant when the domain is X. -/
theorem fixed_sphere (h : Reach X) (c : Exchange X) (a : X)
    (f : X → X) (hf : Continuous f) (eq : ∀ x y, dist (f x) a = dist (f y) a) (x : X) :
    f x = f a := by
  let U := fun z => (slide h a (f z)).val z
  have cont : Continuous U := by
    apply Metric.continuous_iff.mpr
    intro p ε he
    obtain ⟨δ,hd,sub⟩ := Metric.continuous_iff.mp hf p (ε/2) (by linarith)
    refine ⟨min δ (ε/2), lt_min hd (by linarith), fun y hy => ?_⟩
    obtain ⟨l,r⟩ := lt_min_iff.mp hy
    exact (slide_pair h c a (f y) (f p) y p).trans_lt (by linarith [sub y l])
  let u : Shift X := ⟨U,cont,fun y z => by unfold U; rw [slide_dist,slide_dist,eq y z]⟩
  have at_a : u.val a = (slide h a (f a)).val a := rfl
  have first := determined h c u _ at_a
  have same : (slide h a (f x)).val x = (slide h a (f a)).val x := by
    have k := congrArg (fun v : Shift X => v.val x) first
    exact k
  have e := determined h c _ _ same
  exact (slide_to h a (f x)).symm.trans
    ((congrArg (fun v : Shift X => v.val a) e).trans (slide_to _ _ _))

def Still (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a : X) (f : ℝ → X), Continuous f → (∀ s t, dist (f s) a = dist (f t) a) → f 0 = f 1

/-- No continuous path on a sphere can have distinct endpoints. -/
theorem still_of_exchange (h : Reach X) (c : Exchange X) : Still X := by
  intro a f hf eq
  by_contra ne
  have pos : 0 < dist (f 0) (f 1) := dist_pos.mpr ne
  let g := fun p : X => f (dist p (f 0) / dist (f 0) (f 1))
  have cg : Continuous g := hf.comp ((continuous_id.dist continuous_const).div_const _)
  have e : ∀ x y, dist (g x) a = dist (g y) a := fun _ _ => eq _ _
  have same := (fixed_sphere h c a g cg e (f 0)).trans (fixed_sphere h c a g cg e (f 1)).symm
  unfold g at same
  rw [dist_self,zero_div,dist_comm (f 1),div_self pos.ne'] at same
  exact ne same

#print axioms shift_isometry
#print axioms determined
#print axioms mobile_of_exchange
#print axioms fixed_sphere
#print axioms still_of_exchange
end Motion
