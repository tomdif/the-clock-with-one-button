import Branches

/-! Changes of length unit transport all experiments and both operations. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure Similar (X Y : Type*) [MetricSpace X] [MetricSpace Y] extends X ≃ₜ Y where
  unit : ℝ
  pos : 0 < unit
  factor : ∀ x y, dist (toHomeomorph x) (toHomeomorph y) = dist x y / unit

variable (e : Similar X Y)

def Similar.forward (u : Shift X) : Shift Y :=
  ⟨fun y => e.toHomeomorph (u.val (e.toHomeomorph.symm y)),
    e.toHomeomorph.continuous.comp (u.property.1.comp e.toHomeomorph.symm.continuous),by
    intro y z
    obtain ⟨a,rfl⟩ := e.toHomeomorph.surjective y
    obtain ⟨b,rfl⟩ := e.toHomeomorph.surjective z
    simp only [e.toHomeomorph.symm_apply_apply,e.factor,u.property.2 a b]⟩

def Similar.back (u : Shift Y) : Shift X :=
  ⟨fun x => e.toHomeomorph.symm (u.val (e.toHomeomorph x)),
    e.toHomeomorph.symm.continuous.comp (u.property.1.comp e.toHomeomorph.continuous),by
    intro x z
    apply (div_left_inj' e.pos.ne').mp
    rw [← e.factor,← e.factor,e.toHomeomorph.apply_symm_apply,e.toHomeomorph.apply_symm_apply,
      u.property.2]⟩

def Similar.onMoves : Shift X ≃ₜ Shift Y where
  toFun := e.forward
  invFun := e.back
  left_inv u := by
    apply Subtype.ext
    funext x
    simp [Similar.forward,Similar.back]
  right_inv u := by
    apply Subtype.ext
    funext y
    simp [Similar.forward,Similar.back]
  continuous_toFun := (continuous_pi fun y =>
    e.toHomeomorph.continuous.comp (eval_shift (e.toHomeomorph.symm y))).subtype_mk _
  continuous_invFun := (continuous_pi fun x =>
    e.toHomeomorph.symm.continuous.comp (eval_shift (e.toHomeomorph x))).subtype_mk _

lemma Similar.moves_eval (u : Shift X) (x : X) :
    (e.onMoves u).val (e.toHomeomorph x) = e.toHomeomorph (u.val x) := by
  change e.toHomeomorph (u.val (e.toHomeomorph.symm (e.toHomeomorph x))) = _
  rw [e.toHomeomorph.symm_apply_apply]

theorem Similar.preserves (u v w : Shift X) :
    Follows (e.onMoves u) (e.onMoves v) (e.onMoves w) ↔ Follows u v w := by
  constructor
  · intro h x
    have t := h (e.toHomeomorph x)
    rw [e.moves_eval,e.moves_eval,e.moves_eval] at t
    exact e.toHomeomorph.injective t
  intro h y
  obtain ⟨x,rfl⟩ := e.toHomeomorph.surjective y
  rw [e.moves_eval,e.moves_eval,e.moves_eval,h]

lemma Similar.reverse (u v w : Shift Y) :
    Follows (e.onMoves.symm u) (e.onMoves.symm v) (e.onMoves.symm w) ↔ Follows u v w := by
  rw [← e.preserves,e.onMoves.apply_symm_apply,e.onMoves.apply_symm_apply,e.onMoves.apply_symm_apply]

def Similar.onRules : Rule X ≃ Rule Y where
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

lemma Similar.rules_eval (F : Rule X) (u : Shift X) :
    (e.onRules F).val (e.onMoves u) = e.onMoves (F.val u) := by
  change e.onMoves (F.val (e.onMoves.symm (e.onMoves u))) = _
  rw [e.onMoves.symm_apply_apply]

theorem Similar.reads {n : Rule Y ≃ ℤ} (hn : Reads n) : Reads (e.onRules.trans n) := by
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
lemma Similar.stationary (u : Shift X) :
    (∀ y, (e.onMoves u).val y = y) ↔ (∀ x, u.val x = x) := by
  constructor
  · intro h x
    exact e.toHomeomorph.injective ((e.moves_eval u x).symm.trans (h _))
  intro h y
  obtain ⟨x,rfl⟩ := e.toHomeomorph.surjective y
  rw [e.moves_eval,h]

lemma Similar.erases (F : Rule X) (u : Shift X) :
    u ∈ Erased F ↔ e.onMoves u ∈ Erased (e.onRules F) := by
  unfold Erased
  simp only [Set.mem_ofPred_eq,e.rules_eval,e.stationary]

theorem Similar.erased_count (F : Rule X) :
    Nat.card (Erased F) = Nat.card (Erased (e.onRules F)) :=
  Nat.card_congr (Equiv.subtypeEquiv e.onMoves.toEquiv (fun u => e.erases F u))

lemma Similar.erased_le (F G : Rule X) :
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
lemma Similar.reaches (h : Reach X) : Reach Y := by
  intro u v
  obtain ⟨a,rfl⟩ := e.toHomeomorph.surjective u
  obtain ⟨b,rfl⟩ := e.toHomeomorph.surjective v
  exact ⟨_,(e.moves_eval (slide h a b) a).trans (congrArg _ (slide_to _ _ _))⟩

include e in
lemma Similar.composes (cl : Compose X) : Compose Y := by
  intro s t
  obtain ⟨u,rfl⟩ := e.onMoves.surjective s
  obtain ⟨v,rfl⟩ := e.onMoves.surjective t
  obtain ⟨w,hw⟩ := cl u v
  exact ⟨_,(e.preserves u v w).mpr hw⟩

include e in
lemma Similar.travels (tr : Travel X) : Travel Y := by
  intro u v
  obtain ⟨x,rfl⟩ := e.toHomeomorph.surjective u
  obtain ⟨y,rfl⟩ := e.toHomeomorph.surjective v
  obtain ⟨f,hf⟩ := tr x y
  have ok {s : ℝ} (hs : s ∈ Icc 0 (dist (e.toHomeomorph x) (e.toHomeomorph y))) :
      s * e.unit ∈ Icc 0 (dist x y) := by
    rw [e.factor] at hs
    exact ⟨mul_nonneg hs.1 e.pos.le,(le_div_iff₀ e.pos).mp hs.2⟩
  refine ⟨fun t => e.toHomeomorph (f (t*e.unit)),?_,?_,?_⟩
  · simp only [zero_mul,hf.start]
  · simp only [e.factor,div_mul_cancel₀ _ e.pos.ne',hf.finish]
  intro s hs t ht
  rw [e.factor,hf.exactDist _ (ok hs) _ (ok ht),← sub_mul,abs_mul,abs_of_pos e.pos,
    mul_div_cancel_right₀ _ e.pos.ne']

#print axioms Similar.preserves
#print axioms Similar.reads
#print axioms Similar.erased_count
end Motion
