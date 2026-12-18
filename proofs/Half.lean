import Line

/-! The line admits a coherent half of the identity rule. Integer arithmetic
excludes such a rule even without specifying the unit of an interpretation. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

def identityRule (X : Type*) [MetricSpace X] : Rule X :=
  ⟨id,continuous_id,fun _ _ _ e => e⟩

def Halves (X : Type*) [MetricSpace X] : Prop :=
  ∃ F : Rule X, Plus F F (identityRule X)

theorem arithmetic_indivisible {n : Rule X ≃ ℤ} (hn : Reads n) : ¬ Halves X := by
  have e : n (identityRule X) = 1 := by
    let F := n.symm 1
    have d : Times (identityRule X) F F := fun _ => rfl
    have t := (hn.2 _ _ _).mp d
    rw [show n F = 1 from n.apply_symm_apply 1,mul_one] at t
    exact t.symm
  rintro ⟨F,hF⟩
  have q := (hn.1 _ _ _).mp hF
  omega

variable (e : X ≃ᵢ ℝ)

def offset (u : Shift X) := e (u.val (e.symm 0))

def drift (r : ℝ) : Shift X :=
  ⟨fun x => e.symm (r + e x), e.symm.continuous.comp (continuous_const.add e.continuous),
    fun x y => by
      rw [← e.dist_eq _ x, ← e.dist_eq _ y, e.apply_symm_apply, e.apply_symm_apply,
        Real.dist_eq, Real.dist_eq, add_sub_cancel_right, add_sub_cancel_right]⟩

lemma drift_apply (r : ℝ) (x : X) : e ((drift e r).val x) = r + e x :=
  e.apply_symm_apply _

theorem line_shift (st : Still X) (u : Shift X) (x : X) :
    e (u.val x) = offset e u + e x := by
  let f := fun t : ℝ => e.symm (e (u.val (e.symm (t*e x))) - (t*e x))
  have cont : Continuous f := by
    have c := continuous_id.mul (continuous_const (y:=e x) (X:=ℝ))
    exact e.symm.continuous.comp
      ((e.continuous.comp (u.property.1.comp (e.symm.continuous.comp c))).sub c)
  have d (t : ℝ) : dist (f t) (e.symm 0) =
      dist (u.val (e.symm (t*e x))) (e.symm (t*e x)) := by
    unfold f
    rw [e.symm.dist_eq,← e.dist_eq (u.val _),e.apply_symm_apply,
        Real.dist_eq,Real.dist_eq,sub_zero]
  have fixed := st (e.symm 0) f cont (fun s t => by rw [d,d,u.property.2])
  have eq := congrArg (fun z => e z) fixed
  simp only [f,zero_mul,one_mul,sub_zero,e.apply_symm_apply,e.symm_apply_apply] at eq
  exact sub_eq_iff_eq_add.mp eq.symm

lemma offset_comp (st : Still X) {u v w : Shift X} (follow : Follows u v w) :
    offset e w = offset e u + offset e v := by
  change e (w.val (e.symm 0)) = _
  rw [follow,line_shift e st u]
  rfl

include e in
theorem line_halves (st : Still X) : Halves X := by
  let H := fun u => drift e (offset e u / 2)
  have hc : Continuous H := by
    have c : Continuous (offset e) := e.continuous.comp (eval_shift _)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    exact e.symm.continuous.comp ((c.div_const 2).add continuous_const)
  have follows (u v w : Shift X) (hw : Follows u v w) : Follows (H u) (H v) (H w) := by
    intro x
    apply e.injective
    unfold H
    rw [drift_apply,drift_apply,drift_apply,offset_comp e st hw]
    ring
  refine ⟨⟨H,hc,follows⟩,?_⟩
  intro u x
  change u.val x = (H u).val ((H u).val x)
  apply e.injective
  unfold H
  rw [drift_apply,drift_apply,line_shift e st u]
  ring

#print axioms arithmetic_indivisible
#print axioms line_shift
#print axioms line_halves
end Motion
