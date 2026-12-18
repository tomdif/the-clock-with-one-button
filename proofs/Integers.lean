import Motions
import Classification

/-! There is exactly one numerical interpretation of both observable operations. -/
open CircleIntegerGeometry
noncomputable section
namespace Motion
variable {X : Type*} [MetricSpace X]

/-- No coordinate choices occur in the required interpretation of the two relations. -/
def Reads (n : Rule X ≃ ℤ) :=
  (∀ F G H, Plus F G H ↔ n H = n F + n G) ∧
  (∀ F G H, Times F G H ↔ n H = n F * n G)

variable (e : X ≃ᵢ S1) (tr : Travel X)

include tr in
lemma add_turn (F : Rule X) (x y : S1) :
    amount e (F.val (turn e (x+y))) =
      amount e (F.val (turn e x)) + amount e (F.val (turn e y)) := by
  have h : Follows (turn e x) (turn e y) (turn e (x+y)) := by
    rw [follows_iff e tr, amount_turn, amount_turn, amount_turn]
  exact (follows_iff e tr _ _ _).mp (F.property.2 _ _ _ h)

def readRule (e : X ≃ᵢ S1) (tr : Travel X) (F : Rule X) : CircleEnd where
  hom :=
    { toFun := fun x => amount e (F.val (turn e x))
      map_zero' := by
        have h := add_turn e tr F 0 0
        rw [zero_add] at h
        exact (add_left_cancel (h.symm.trans (add_zero _).symm))
      map_add' := add_turn e tr F
      continuous_toFun := (amount_cont e).comp (F.property.1.comp (turn_cont e)) }

lemma read_apply (F : Rule X) (r : S1) :
    readRule e tr F r = amount e (F.val (turn e r)) := rfl

lemma read_amount (F : Rule X) (u : Shift X) :
    readRule e tr F (amount e u) = amount e (F.val u) := by
  rw [read_apply, turn_amount e tr]

theorem reads_all : Function.Bijective (readRule e tr) := by
  constructor
  · intro F G eq
    apply Subtype.ext
    funext u
    apply amount_inj e tr
    rw [← read_amount e tr, ← read_amount e tr, eq]
  intro f
  let g : Shift X → Shift X := fun u => turn e (f (amount e u))
  have comp : ∀ u v w, Follows u v w → Follows (g u) (g v) (g w) := by
    intro u v w h
    rw [follows_iff e tr] at h ⊢
    unfold g
    rw [amount_turn, amount_turn, amount_turn, h, f.map_add]
  let G : Rule X := ⟨g, (turn_cont e).comp (f.continuous.comp (amount_cont e)), comp⟩
  refine ⟨G, CircleEnd.ext_fun fun r => ?_⟩
  change amount e (turn e (f (amount e (turn e r)))) = f r
  rw [amount_turn, amount_turn]
theorem plus_iff (F G H : Rule X) :
    Plus F G H ↔ readRule e tr H = readRule e tr F + readRule e tr G := by
  constructor
  · intro h
    apply CircleEnd.ext_fun
    intro r
    exact (follows_iff e tr _ _ _).mp (h (turn e r))
  intro h u
  rw [follows_iff e tr, ← read_amount e tr, ← read_amount e tr, ← read_amount e tr, h]
  rfl

theorem times_iff (F G H : Rule X) :
    Times F G H ↔ readRule e tr H = readRule e tr F * readRule e tr G := by
  constructor
  · intro h
    apply CircleEnd.ext_fun
    intro r
    rw [CircleEnd.mul_apply, read_apply e tr H, h, read_apply e tr G, read_amount e tr]
  intro h u
  apply amount_inj e tr
  rw [← read_amount e tr H, h, CircleEnd.mul_apply, read_amount e tr G, read_amount e tr F]

theorem unique_label (u v : Rule X ≃ ℤ) (hu : Reads u) (hv : Reads v) : u = v := by
  let f : ℤ ≃+* ℤ :=
    { u.symm.trans v with
      map_add' := by
        intro a b
        apply (hv.1 _ _ _).mp
        apply (hu.1 _ _ _).mpr
        simp
      map_mul' := by
        intro a b
        apply (hv.2 _ _ _).mp
        apply (hu.2 _ _ _).mpr
        simp }
  have fix (n : ℤ) : f n = n := by simp
  apply Equiv.ext
  intro F
  have h : v (u.symm (u F)) = u F := fix (u F)
  rw [u.symm_apply_apply] at h
  exact h.symm

/-- Main theorem. Exactly one bijection reads composition of motions as addition and
composition of rules as multiplication. The statement never mentions a circle chart. -/
theorem forced_integers [CompactSpace X] (sc : Span X) (travel : Travel X)
    (mob : Mobile X) (gt : Gate X) : ∃! n : Rule X ≃ ℤ, Reads n := by
  obtain ⟨k⟩ := forced_circle sc travel mob gt
  obtain ⟨φ, _⟩ := circleEnd_ringEquiv_int
  let n := (Equiv.ofBijective _ (reads_all k travel)).trans φ.toEquiv
  have hn : Reads n := by
    constructor
    · intro F G H
      change Plus F G H ↔ φ (readRule k travel H) = φ (readRule k travel F) + φ (readRule k travel G)
      rw [plus_iff k travel, ← map_add, φ.injective.eq_iff]
    intro F G H
    change Times F G H ↔ φ (readRule k travel H) = φ (readRule k travel F) * φ (readRule k travel G)
    rw [times_iff k travel, ← map_mul, φ.injective.eq_iff]
  exact ⟨n,hn,fun m hm => unique_label m n hm hn⟩

#print axioms reads_all
#print axioms plus_iff
#print axioms times_iff
#print axioms unique_label
#print axioms forced_integers
end Motion
