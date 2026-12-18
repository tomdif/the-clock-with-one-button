import Center
import CircleStops

/-! The integers can also be selected by a purely algebraic invariance
test on the composition table of the moves. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

def Respects (g : Shift X → Shift X) : Prop :=
  ∀ u v w, Follows u v w → Follows (g u) (g v) (g w)

def Central (F : Shift X → Shift X) : Prop :=
  ∀ g : Shift X → Shift X, Respects g → ∀ u, F (g u) = g (F u)

theorem shift_coordinates (e : Similar X S1) :
    ∃ E : Shift X ≃ₜ S1, ∀ u v w, Follows u v w ↔ E w = E u + E v := by
  let r := IsometryEquiv.refl S1
  let t : Shift S1 ≃ₜ S1 :=
    ⟨⟨amount r,turn r,turn_amount r circle_travel,amount_turn r⟩,amount_cont r,turn_cont r⟩
  refine ⟨e.onMoves.trans t,fun u v w => ?_⟩
  exact (e.preserves _ _ _).symm.trans (follows_iff r circle_travel _ _ _)

variable (E : Shift X ≃ₜ S1) (law : ∀ u v w, Follows u v w ↔ E w = E u + E v)
include law

def abstractAction (g : Shift X → Shift X) (hg : Respects g) : S1 →+ S1 where
  toFun x := E (g (E.symm x))
  map_zero' := by
    have e := (law _ _ _).mp (hg (E.symm 0) (E.symm 0) (E.symm 0)
      ((law _ _ _).mpr (by simp)))
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  map_add' x y := (law _ _ _).mp (hg (E.symm x) (E.symm y) (E.symm (x+y))
    ((law _ _ _).mpr (by simp)))

theorem central_scalar (F : Shift X → Shift X) :
    Central F ↔ ∃ n : ℤ, ∀ u, E (F u) = n • E u := by
  constructor
  · intro c
    let f := fun x => E (F (E.symm x))
    have h : ∀ (g : S1 →+ S1) (x : S1), f (g x) = g (f x) := by
      intro g x
      let G := fun u => E.symm (g (E u))
      have hg : Respects G := by
        intro u v w l
        rw [law]
        simp only [G,E.apply_symm_apply,(law _ _ _).mp l,map_add]
      have eq := congrArg E (c G hg (E.symm x))
      simpa only [f,G,E.apply_symm_apply] using eq
    obtain ⟨n,eq,_⟩ := (center_circle f).mp h
    exact ⟨n,fun u => by simpa only [f,E.symm_apply_apply] using eq (E u)⟩
  rintro ⟨n,hn⟩ g hg u
  let G := abstractAction E law g hg
  have H (x : Shift X) : G (E x) = E (g x) := by
    change E (g (E.symm (E x))) = _
    rw [E.symm_apply_apply]
  apply E.injective
  rw [hn,← H,← H,hn,map_zsmul]

theorem continuous_scalar (F : Shift X → Shift X) :
    (Continuous F ∧ Respects F) ↔ ∃ n : ℤ, ∀ u, E (F u) = n • E u := by
  constructor
  · rintro ⟨cont,h⟩
    let f : CircleEnd := ⟨abstractAction E law F h,
      E.continuous.comp (cont.comp E.symm.continuous)⟩
    obtain ⟨t,eq⟩ := circleEnd_ringEquiv_int
    have w : f = endOfInt (t f) := (t.symm_apply_apply f).symm.trans (eq _)
    refine ⟨t f,fun u => ?_⟩
    have a : f (E u) = E (F u) := by
      change E (F (E.symm (E u))) = _
      rw [E.symm_apply_apply]
    exact a.symm.trans (congrArg (fun b : CircleEnd => b (E u)) w)
  rintro ⟨n,h⟩
  constructor
  · have eq : F = E.symm ∘ (endOfInt n) ∘ E := by
      funext u
      simp only [Function.comp_apply,endOfInt_apply,← h,E.symm_apply_apply]
    rw [eq]
    exact E.symm.continuous.comp ((endOfInt n).continuous.comp E.continuous)
  intro u v w e
  rw [law,h,h,h,(law _ _ _).mp e,smul_add]

omit law in
theorem central_iff_rule (e : Similar X S1) (F : Shift X → Shift X) :
    Central F ↔ Continuous F ∧ Respects F := by
  obtain ⟨t,l⟩ := shift_coordinates e
  exact (central_scalar t l F).trans (continuous_scalar t l F).symm

#print axioms shift_coordinates
#print axioms central_scalar
#print axioms continuous_scalar
#print axioms central_iff_rule
end Motion
