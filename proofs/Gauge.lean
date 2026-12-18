import Return

/-! Rules can distinguish the equality of two distances. They cannot
by themselves recover a numerical distance scale from this information. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure Gauge (X Y : Type*) [MetricSpace X] [MetricSpace Y] extends X ≃ₜ Y where
  equal : ∀ x y z w,
    dist (toHomeomorph x) (toHomeomorph y) = dist (toHomeomorph z) (toHomeomorph w) ↔
      dist x y = dist z w

variable (e : Gauge X Y)

def Gauge.forward (u : Shift X) : Shift Y :=
  ⟨fun y => e.toHomeomorph (u.val (e.toHomeomorph.symm y)),
    e.toHomeomorph.continuous.comp (u.property.1.comp e.toHomeomorph.symm.continuous),by
    intro y z
    obtain ⟨a,rfl⟩ := e.toHomeomorph.surjective y
    obtain ⟨b,rfl⟩ := e.toHomeomorph.surjective z
    simp only [e.toHomeomorph.symm_apply_apply,e.equal,u.property.2 a b]⟩

def Gauge.back (u : Shift Y) : Shift X :=
  ⟨fun x => e.toHomeomorph.symm (u.val (e.toHomeomorph x)),
    e.toHomeomorph.symm.continuous.comp (u.property.1.comp e.toHomeomorph.continuous),by
    intro x z
    apply (e.equal _ _ _ _).mp
    rw [e.toHomeomorph.apply_symm_apply,e.toHomeomorph.apply_symm_apply,
      u.property.2]⟩

def Gauge.onMoves : Shift X ≃ₜ Shift Y where
  toFun := e.forward
  invFun := e.back
  left_inv u := by
    apply Subtype.ext
    funext x
    simp [Gauge.forward,Gauge.back]
  right_inv u := by
    apply Subtype.ext
    funext y
    simp [Gauge.forward,Gauge.back]
  continuous_toFun := (continuous_pi fun y =>
    e.toHomeomorph.continuous.comp (eval_shift (e.toHomeomorph.symm y))).subtype_mk _
  continuous_invFun := (continuous_pi fun x =>
    e.toHomeomorph.symm.continuous.comp (eval_shift (e.toHomeomorph x))).subtype_mk _

lemma Gauge.moves_eval (u : Shift X) (x : X) :
    (e.onMoves u).val (e.toHomeomorph x) = e.toHomeomorph (u.val x) := by
  change e.toHomeomorph (u.val (e.toHomeomorph.symm (e.toHomeomorph x))) = _
  rw [e.toHomeomorph.symm_apply_apply]

theorem Gauge.preserves (u v w : Shift X) :
    Follows (e.onMoves u) (e.onMoves v) (e.onMoves w) ↔ Follows u v w := by
  constructor
  · intro h x
    have t := h (e.toHomeomorph x)
    rw [e.moves_eval,e.moves_eval,e.moves_eval] at t
    exact e.toHomeomorph.injective t
  intro h y
  obtain ⟨x,rfl⟩ := e.toHomeomorph.surjective y
  rw [e.moves_eval,e.moves_eval,e.moves_eval,h]

lemma Gauge.reverse (u v w : Shift Y) :
    Follows (e.onMoves.symm u) (e.onMoves.symm v) (e.onMoves.symm w) ↔ Follows u v w := by
  rw [← e.preserves,e.onMoves.apply_symm_apply,e.onMoves.apply_symm_apply,e.onMoves.apply_symm_apply]

def Gauge.onRules : Rule X ≃ Rule Y where
  toFun F := ⟨fun u => e.onMoves (F.val (e.onMoves.symm u)),
    e.onMoves.continuous.comp (F.property.1.comp e.onMoves.symm.continuous),
    fun u v w h => (e.preserves _ _ _).mpr
      (F.property.2 _ _ _ ((e.reverse u v w).mpr h))⟩
  invFun G := ⟨fun u => e.onMoves.symm (G.val (e.onMoves u)),
    e.onMoves.symm.continuous.comp (G.property.1.comp e.onMoves.continuous),
    fun u v w h => (e.reverse _ _ _).mpr
      (G.property.2 _ _ _ ((e.preserves u v w).mpr h))⟩
  left_inv F := by
    apply Subtype.ext
    funext x
    simp
  right_inv G := by
    apply Subtype.ext
    funext x
    simp

lemma Gauge.rules_eval (F : Rule X) (u : Shift X) :
    (e.onRules F).val (e.onMoves u) = e.onMoves (F.val u) := by
  change e.onMoves (F.val (e.onMoves.symm (e.onMoves u))) = _
  rw [e.onMoves.symm_apply_apply]

theorem Gauge.reads {n : Rule Y ≃ ℤ} (hn : Reads n) : Reads (e.onRules.trans n) := by
  constructor
  · intro F G H
    simp only [Equiv.trans_apply,← hn.1]
    constructor
    · intro h u
      obtain ⟨v,rfl⟩ := e.onMoves.surjective u
      rw [e.rules_eval,e.rules_eval,e.rules_eval,e.preserves]
      exact h v
    intro h u
    have t := h (e.onMoves u)
    rwa [e.rules_eval,e.rules_eval,e.rules_eval,e.preserves] at t
  intro F G H
  simp only [Equiv.trans_apply,← hn.2]
  constructor
  · intro h u
    obtain ⟨v,rfl⟩ := e.onMoves.surjective u
    rw [e.rules_eval,e.rules_eval,e.rules_eval,h]
  intro h u
  have t := h (e.onMoves u)
  rw [e.rules_eval,e.rules_eval,e.rules_eval] at t
  exact e.onMoves.injective t
lemma Gauge.stationary (u : Shift X) :
    (∀ y, (e.onMoves u).val y = y) ↔ (∀ x, u.val x = x) := by
  constructor
  · intro h x
    exact e.toHomeomorph.injective ((e.moves_eval u x).symm.trans (h _))
  intro h y
  obtain ⟨x,rfl⟩ := e.toHomeomorph.surjective y
  rw [e.moves_eval,h]

lemma Gauge.erases (F : Rule X) (u : Shift X) :
    u ∈ Erased F ↔ e.onMoves u ∈ Erased (e.onRules F) := by
  unfold Erased
  simp only [Set.mem_ofPred_eq,e.rules_eval,e.stationary]

theorem Gauge.erased_count (F : Rule X) :
    Nat.card (Erased F) = Nat.card (Erased (e.onRules F)) :=
  Nat.card_congr (Equiv.subtypeEquiv e.onMoves.toEquiv (fun u => e.erases F u))

lemma Gauge.erased_le (F G : Rule X) :
    Erased F ⊆ Erased G ↔ Erased (e.onRules F) ⊆ Erased (e.onRules G) := by
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := e.onMoves.surjective v
    rw [← e.erases,← e.erases]
    exact fun hu => h hu
  intro h u
  rw [e.erases,e.erases G]
  exact fun hu => h hu

include e in
lemma Gauge.reaches (h : Reach X) : Reach Y := by
  intro u v
  obtain ⟨a,rfl⟩ := e.toHomeomorph.surjective u
  obtain ⟨b,rfl⟩ := e.toHomeomorph.surjective v
  exact ⟨_,(e.moves_eval (slide h a b) a).trans (congrArg _ (slide_to _ _ _))⟩

include e in
lemma Gauge.composes (cl : Compose X) : Compose Y := by
  intro s t
  obtain ⟨u,rfl⟩ := e.onMoves.surjective s
  obtain ⟨v,rfl⟩ := e.onMoves.surjective t
  obtain ⟨w,hw⟩ := cl u v
  exact ⟨_,(e.preserves u v w).mpr hw⟩

theorem Gauge.arithmetic (e : Gauge X Y) (arith : Arithmetic Y) : Arithmetic X := by
  obtain ⟨n,⟨hn,card,dvd,_⟩,_⟩ := arith
  have h := e.reads hn
  refine ⟨e.onRules.trans n,⟨h,?_,?_,order_test h⟩,fun m hm => unique_label m _ hm.1 h⟩
  · intro F hf
    exact (e.erased_count F).trans (card _ hf)
  intro F G
  exact (e.erased_le F G).trans (dvd _ _)

#print axioms Gauge.preserves
#print axioms Gauge.reads
#print axioms Gauge.erased_count
#print axioms Gauge.arithmetic
end Motion
