import Warp
import Criterion
import Test

/-! The diameter and equilateral side provide an intrinsic ratio detecting
every member of the family, even if arbitrary changes of unit are allowed. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable (c : Parameter)

lemma squash_frac {k : ℝ} (h : 0 < k) :
    squash c (1/k) = 1/(k+c.val) := by
  have hc := c.property
  unfold squash
  rw [div_eq_iff (by positivity : (1+c.val*(1/k)) ≠ 0)]
  field_simp

theorem warped_diameter :
    (∀ x y : Warped c, dist x y ≤ 1/(2+c.val)) ∧
      ∃ x y : Warped c, dist x y = 1/(2+c.val) := by
  rw [← squash_frac c (show (0:ℝ) < 2 by norm_num)]
  obtain ⟨a,b,d⟩ := circle_span.2
  exact ⟨fun x y => squash_mono c dist_nonneg (circle_span.1 x.pt y.pt),
    ⟨a⟩,⟨b⟩,congrArg (squash c) d⟩

def Equilateral {X : Type*} [MetricSpace X] (x y z : X) :=
  0 < dist x y ∧ dist x z = dist x y ∧ dist y z = dist x y

theorem warped_triangle :
    (∀ x y z : Warped c, Equilateral x y z → dist x y = 1/(3+c.val)) ∧
      ∃ x y z : Warped c, Equilateral x y z := by
  constructor
  · intro x y z h
    unfold Equilateral at h
    simp only [warp_d,squash_inj c dist_nonneg dist_nonneg] at h
    obtain ⟨pos,hx,hy⟩ := h
    have raw : 0 < dist x.pt y.pt := by
      by_contra! hn
      rw [le_antisymm hn dist_nonneg] at pos
      simp [squash] at pos
    have tri : Strict x.pt y.pt z.pt := by
      unfold Strict StrictSides
      rw [hx,hy]
      exact ⟨by linarith,by linarith,by linarith⟩
    have eq := circle_perimeter tri
    rw [perimeter,hx,hy] at eq
    rw [warp_d,show dist x.pt y.pt = 1/3 by linarith]
    exact squash_frac _ (by norm_num)
  refine ⟨⟨circleMk (1/3)⟩,⟨circleMk (-(1/3))⟩,⟨0⟩,?_⟩
  simp only [Equilateral,warp_d,dist_zero_right,circleMk_norm_eq_abs (show |(1:ℝ)/3| ≤ 1/2 by norm_num),
    circleMk_norm_eq_abs (show |-(1/3:ℝ)| ≤ 1/2 by norm_num),
    across (show (1/3:ℝ) ∈ Icc 0 (1/2) by constructor <;> norm_num)
      (show (1/3:ℝ) ∈ Icc 0 (1/2) by constructor <;> norm_num)]
  norm_num
  exact div_pos (by norm_num) (denom _ (by norm_num))

theorem different_rulers {k : Parameter} (e : Similar (Warped c) (Warped k)) : c = k := by
  have hc := c.property
  have hk := k.property
  have h := e.pos
  have diam : 1/(2+k.val) = (1/(2+c.val))/e.unit := by
    apply le_antisymm
    · obtain ⟨x,y,eq⟩ := (warped_diameter k).2
      obtain ⟨u,rfl⟩ := e.toHomeomorph.surjective x
      obtain ⟨v,rfl⟩ := e.toHomeomorph.surjective y
      rw [← eq,e.factor]
      exact div_le_div_of_nonneg_right ((warped_diameter c).1 u v) h.le
    obtain ⟨x,y,eq⟩ := (warped_diameter c).2
    rw [← eq,← e.factor]
    exact (warped_diameter k).1 _ _
  obtain ⟨x,y,z,tri⟩ := (warped_triangle c).2
  have t : Equilateral (e.toHomeomorph x) (e.toHomeomorph y) (e.toHomeomorph z) := by
    unfold Equilateral
    rw [e.factor,e.factor,e.factor,tri.2.1,tri.2.2]
    exact ⟨div_pos tri.1 h,rfl,rfl⟩
  have sides := (warped_triangle k).1 _ _ _ t
  rw [e.factor,(warped_triangle c).1 _ _ _ tri] at sides
  have d : 2+k.val = (2+c.val)*e.unit := by
    field_simp at diam
    linarith
  have s : 3+k.val = (3+c.val)*e.unit := by
    field_simp at sides
    linarith
  have unit : e.unit = 1 := by linarith
  rw [unit] at d
  exact Subtype.ext (by linarith)

def flatParameter : Parameter := ⟨0,le_rfl⟩

def plainCircle : Similar S1 (Warped flatParameter) where
  toHomeomorph := (unwarp flatParameter).toHomeomorph.symm
  unit := 1
  pos := one_pos
  factor := by
    intro x y
    change squash flatParameter (dist x y) = _
    simp [squash,flatParameter]

theorem arithmetic_without_circle (pos : 0 < c.val) :
    Arithmetic (Warped c) ∧ CompactSpace (Warped c) ∧
    ¬ Nonempty (Similar (Warped c) S1) := by
  refine ⟨warped_arithmetic c,warped_compact c,?_⟩
  rintro ⟨e⟩
  let f : Similar (Warped c) (Warped flatParameter) :=
    ⟨e.toHomeomorph.trans plainCircle.toHomeomorph,e.unit,e.pos,fun x y => by
      change dist (plainCircle.toHomeomorph (e.toHomeomorph x))
        (plainCircle.toHomeomorph (e.toHomeomorph y)) = _
      rw [plainCircle.factor,e.factor]
      exact div_one _⟩
  have same := congrArg Subtype.val (different_rulers c f)
  exact pos.ne' same

#print axioms warped_diameter
#print axioms warped_triangle
#print axioms different_rulers
#print axioms arithmetic_without_circle
end Motion
