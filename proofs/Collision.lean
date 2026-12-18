import Ticks
import Transport

/-! If a continuous displacement can vary at fixed length, then some
constant-displacement map merges two different points. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

def Interpolate (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b x y : X, a ≠ b → ∃ f : X → X, Continuous f ∧ f a = x ∧ f b = y

theorem interpolate_paths (tr : Travel X) : Interpolate X := by
  intro a b x y h
  obtain ⟨g,hg⟩ := tr x y
  have dp := dist_pos.mpr h
  let t := fun z : X => min (dist x y) (dist x y * (dist z a / dist a b))
  have c : Continuous t :=
    continuous_const.min (continuous_const.mul ((continuous_id.dist continuous_const).div_const _))
  have ran (z) : t z ∈ Icc 0 (dist x y) := by
    unfold t
    exact ⟨le_min dist_nonneg (by positivity),min_le_left _ _⟩
  refine ⟨fun z => g (t z),hg.cont.comp_continuous c ran,?_,?_⟩
  · simp [t,hg.start]
  · dsimp only [t]
    rw [dist_comm b a,div_self dp.ne',mul_one,min_self,hg.finish]

variable (T : Table X)

lemma Table.norm (a x : X) : dist (T.plus a x) x = dist a T.o := by
  have e := T.same a T.o x
  rwa [T.neutral] at e

def Table.translate (a : X) : Shift X := ⟨T.plus a,T.jp.subst continuous_const continuous_id,
  fun x y => (T.norm a x).trans (T.norm a y).symm⟩

lemma Table.shift_norm (u : Shift X) (x y : X) :
    dist (T.minus (u.val x) x) T.o = dist (T.minus (u.val y) y) T.o := by
  rw [← T.norm _ x,← T.norm (T.minus (u.val y) y) y,T.undo,T.undo,u.property.2]

theorem Table.constant (it : Interpolate X) (inj : FaithfulMove X)
    {d : X → X} (hc : Continuous d) (length : ∀ x y, dist (d x) T.o = dist (d y) T.o)
    (x y : X) : d x = d y := by
  by_contra ne
  obtain ⟨f,cf,eq,eq'⟩ := it (d x) (d y) y x ne
  let w : Shift X := ⟨fun z => T.plus (d (f z)) z,
    T.jp.subst (hc.comp cf) continuous_id,
    fun s t => by rw [T.norm,T.norm,length]⟩
  apply ne
  apply inj w
  change T.plus (d (f (d x))) (d x) = T.plus (d (f (d y))) (d y)
  rw [eq,eq',T.symm]

theorem Table.translation (it : Interpolate X) (inj : FaithfulMove X) (u : Shift X) :
    ∃ r : X, ∀ x, u.val x = T.plus r x := by
  let d := fun x => T.minus (u.val x) x
  have c : Continuous d := T.jm.subst u.property.1 continuous_id
  refine ⟨d T.o,fun x => ?_⟩
  rw [← T.constant it inj c (T.shift_norm u) x T.o]
  exact (T.undo _ _).symm

include T in
theorem table_reach : Reach X :=
  fun x y => ⟨T.translate (T.minus y x), T.undo y x⟩

include T in
theorem table_composition (it : Interpolate X) (inj : FaithfulMove X) : Compose X := by
  intro u v
  obtain ⟨a,ha⟩ := T.translation it inj u
  obtain ⟨b,hb⟩ := T.translation it inj v
  refine ⟨T.translate (T.plus a b),fun x => ?_⟩
  rw [ha,hb]
  exact T.assoc a b x

include T in
theorem table_exchange (it : Interpolate X) (inj : FaithfulMove X) : Exchange X := by
  intro u v x
  obtain ⟨a,ha⟩ := T.translation it inj u
  obtain ⟨b,hb⟩ := T.translation it inj v
  rw [ha,hb,hb,ha,← T.assoc,← T.assoc,T.symm a b]

#print axioms interpolate_paths
#print axioms Table.constant
#print axioms Table.translation
#print axioms table_reach
#print axioms table_composition
#print axioms table_exchange
end Motion
