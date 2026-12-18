import Gauge

/-! A continuum of metrics with the same arithmetic, shifts, and rules. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

abbrev Parameter := {c : ℝ // 0 ≤ c}
def squash (c : Parameter) (t : ℝ) := t / (1 + c.val*t)

variable (c : Parameter)

lemma denom {t : ℝ} (h : 0 ≤ t) : 0 < 1+c.val*t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg c.property h)

lemma squash_lt {s t : ℝ} (l : 0 ≤ s) (d : s < t) : squash c s < squash c t := by
  unfold squash
  rw [div_lt_div_iff₀ (denom c l) (denom c (l.trans d.le))]
  linarith

lemma squash_inj {s t : ℝ} (l : 0 ≤ s) (r : 0 ≤ t) :
    squash c s = squash c t ↔ s = t := by
  constructor
  · intro eq
    rcases lt_trichotomy s t with h|h|h
    · exact ((squash_lt c l h).ne eq).elim
    · exact h
    exact ((squash_lt c r h).ne eq.symm).elim
  exact congrArg _

lemma squash_mono {s t : ℝ} (l : 0 ≤ s) (h : s ≤ t) : squash c s ≤ squash c t := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact (squash_lt c l e).le

lemma split_squash {s t : ℝ} (l : 0 ≤ s) (r : 0 ≤ t) :
    squash c (s+t) ≤ squash c s + squash c t := by
  have left : 1+c.val*s ≤ 1+c.val*(s+t) := by linarith [mul_nonneg c.property r]
  have right : 1+c.val*t ≤ 1+c.val*(s+t) := by linarith [mul_nonneg c.property l]
  unfold squash
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left l (denom c l) left)
    (div_le_div_of_nonneg_left r (denom c r) right)

structure Warped (c : Parameter) where
  pt : S1

instance : MetricSpace (Warped c) where
  dist x y := squash c (dist x.pt y.pt)
  dist_self := by intro x; simp [squash]
  dist_comm := by intro x y; rw [dist_comm x.pt]
  dist_triangle := by
    intro x y z
    exact (squash_mono c dist_nonneg (dist_triangle x.pt y.pt z.pt)).trans
      (split_squash c dist_nonneg dist_nonneg)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    have eq : squash c (dist x y) = squash c 0 := by simpa only [squash,mul_zero,add_zero,zero_div] using
      (show squash c (dist x y) = 0 from h)
    rw [dist_eq_zero.mp ((squash_inj c dist_nonneg le_rfl).mp eq)]

lemma warp_d (x y : Warped c) : dist x y = squash c (dist x.pt y.pt) := rfl

def unwarp : Gauge (Warped c) S1 where
  toFun := Warped.pt
  invFun := Warped.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨squash c ε,div_pos he (denom c he.le),?_⟩
    intro y hy
    by_contra! no
    exact hy.not_ge (squash_mono c he.le no)
  continuous_invFun := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨ε,he,fun y hy => ?_⟩
    exact lt_of_le_of_lt (div_le_self dist_nonneg
      (le_add_of_nonneg_right (mul_nonneg c.property dist_nonneg))) hy
  equal := by
    intro x y z w
    exact (squash_inj c dist_nonneg dist_nonneg).symm

theorem warped_arithmetic : Arithmetic (Warped c) :=
  (unwarp c).arithmetic circle_arithmetic

theorem warped_compact : CompactSpace (Warped c) := by
  let : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  rw [← isCompact_univ_iff]
  have f := (unwarp c).toHomeomorph.symm
  have im := isCompact_univ.image f.continuous
  rwa [image_univ,f.surjective.range_eq] at im

#print axioms warped_arithmetic
#print axioms warped_compact
end Motion
