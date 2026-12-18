import Basis

/-! Recover rotations as continuous maps of constant displacement.
No group, isometry or inverse property is imposed on these maps. -/
open Set Metric CircleIntegerGeometry
noncomputable section
namespace Motion

variable {X : Type*} [MetricSpace X]

def Shift (X : Type*) [MetricSpace X] :=
  {g : X → X // Continuous g ∧ ∀ x y, dist (g x) x = dist (g y) y}

instance : TopologicalSpace (Shift X) := inferInstanceAs (TopologicalSpace (Subtype _))

def Follows (u v w : Shift X) : Prop := ∀ x, w.val x = u.val (v.val x)

def Rule (X : Type*) [MetricSpace X] :=
  {F : Shift X → Shift X // Continuous F ∧ ∀ u v w, Follows u v w → Follows (F u) (F v) (F w)}

def Plus (F G H : Rule X) := ∀ u, Follows (F.val u) (G.val u) (H.val u)
def Times (F G H : Rule X) := ∀ u, H.val u = F.val (G.val u)

lemma eval_shift (x : X) : Continuous (fun g : Shift X => g.val x) :=
  (continuous_apply x).comp continuous_subtype_val

/-- A continuous function of constant norm into the circle is constant on any path. -/
lemma const_two (tr : Travel X) (h : X → S1) (hc : Continuous h)
    (hcst : ∀ x y, ‖h x‖ = ‖h y‖) (x y : X) : h x = h y := by
  by_contra no
  have alt (z : X) : h z = h x ∨ h z = h y := by
    have u := two_choices (h x)
    have v := two_choices (h y)
    have w := two_choices (h z)
    rw [hcst y x] at v
    rw [hcst z x] at w
    rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;> grind
  obtain ⟨f,hf⟩ := tr x y
  have co : ContinuousOn (fun t => dist (h (f t)) (h x)) (Icc 0 (dist x y)) :=
    (hc.dist continuous_const).comp_continuousOn hf.cont
  have pos : 0 < dist (h y) (h x) := dist_pos.mpr (Ne.symm no)
  have inter : dist (h y) (h x) / 2 ∈
      Icc (dist (h (f 0)) (h x)) (dist (h (f (dist x y))) (h x)) := by
    rw [hf.start, hf.finish, dist_self]
    constructor <;> linarith
  obtain ⟨t, _, eq⟩ := intermediate_value_Icc dist_nonneg co inter
  change dist (h (f t)) (h x) = dist (h y) (h x) / 2 at eq
  rcases alt (f t) with e|e
  · rw [e, dist_self] at eq
    linarith
  rw [e] at eq
  linarith

variable (e : X ≃ᵢ S1)

def amount (g : Shift X) : S1 := e (g.val (e.symm 0))

def turn (r : S1) : Shift X :=
  ⟨fun x => e.symm (r + e x), e.symm.continuous.comp (continuous_const.add e.continuous),
   fun x y => by
     rw [← e.dist_eq _ x, ← e.dist_eq _ y, e.apply_symm_apply, e.apply_symm_apply,
         dist_eq_norm, dist_eq_norm, add_sub_cancel_right, add_sub_cancel_right]⟩

lemma turn_apply (r : S1) (x : X) : e ((turn e r).val x) = r + e x :=
  e.apply_symm_apply _

theorem shift_formula (tr : Travel X) (g : Shift X) (x : X) :
    e (g.val x) = amount e g + e x := by
  have hc : Continuous (fun p => e (g.val p) - e p) :=
    (e.continuous.comp g.property.1).sub e.continuous
  have hn : ∀ p q : X, ‖e (g.val p) - e p‖ = ‖e (g.val q) - e q‖ := by
    intro p q
    rw [← dist_eq_norm, ← dist_eq_norm, e.dist_eq, e.dist_eq, g.property.2]
  have eq := const_two tr _ hc hn x (e.symm 0)
  simp only [e.apply_symm_apply, sub_zero] at eq
  exact sub_eq_iff_eq_add.mp eq

lemma amount_turn (r : S1) : amount e (turn e r) = r := by
  rw [amount, turn_apply, e.apply_symm_apply, add_zero]

lemma turn_amount (tr : Travel X) (g : Shift X) : turn e (amount e g) = g := by
  apply Subtype.ext
  funext x
  exact e.injective ((turn_apply e _ x).trans (shift_formula e tr g x).symm)

lemma amount_inj (tr : Travel X) : Function.Injective (amount e) :=
  Function.LeftInverse.injective (turn_amount e tr)

lemma amount_cont : Continuous (amount e) := e.continuous.comp (eval_shift _)

lemma turn_cont : Continuous (turn e) := by
  exact (continuous_pi fun x => e.symm.continuous.comp
    (continuous_id.add (continuous_const (y := e x)))).subtype_mk _

theorem follows_iff (tr : Travel X) (u v w : Shift X) :
    Follows u v w ↔ amount e w = amount e u + amount e v := by
  constructor
  · intro h
    unfold amount
    rw [h, shift_formula e tr u]
    rfl
  intro h x
  apply e.injective
  rw [shift_formula e tr w, shift_formula e tr u, shift_formula e tr v, h, add_assoc]

#print axioms shift_formula
#print axioms follows_iff
end Motion
