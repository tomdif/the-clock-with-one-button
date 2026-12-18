import Betweenness

/-! Even allowing different integer names in the two calibrations, their
common multiplication maps are exactly the zero and identity maps. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

lemma same_lift {F : ℝ → ℝ} (h : Continuous F) (z : F 0 = 0)
    (p : ∀ x, circleMk (F x) = 0) (t : ℝ) : F t = 0 := by
  obtain ⟨k,e⟩ := (circleMk_eq_zero_iff _).mp (p t)
  have small : |F t| < 1/2 := by
    by_contra! large
    obtain ⟨u,hu⟩ := intermediate_value_univ 0 t h.abs
      (show (1:ℝ)/2 ∈ Icc |F 0| |F t| from ⟨by rw [z,abs_zero]; norm_num,large⟩)
    change |F u| = 1/2 at hu
    have a := circleMk_norm_eq_abs hu.le
    rw [p,norm_zero,hu] at a
    norm_num at a
  rw [← e,abs_lt] at small
  have r : (-1:ℝ) < (k:ℝ) ∧ (k:ℝ) < 1 := by constructor <;> linarith [small.1,small.2]
  have v : (-1:ℤ) < k ∧ k < 1 := by exact_mod_cast r
  rw [← e,show k = 0 by omega,Int.cast_zero]

lemma lift_int (c : ℝ) (n : ℤ) : adjustLift c n = n := by
  simp [adjustLift,map_add,circleMk_intCast]

theorem only_zero_one {c : ℝ} (pc : 0 < c) (n m : ℤ) :
    (∀ x : S1, adjust c (n • x) = m • adjust c x) ↔ n = m ∧ (n = 0 ∨ n = 1) := by
  constructor
  · intro h
    let d := fun x : ℝ => adjustLift c ((n:ℝ)*x)-(m:ℝ)*adjustLift c x
    have cont : Continuous d := ((lift_cont c).comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (lift_cont c))
    have z : d 0 = 0 := by simp [d,adjustLift]
    have zero (x : ℝ) : circleMk (d x) = 0 := by
      unfold d
      rw [map_sub,← adjust_coe,← zsmul_eq_mul,← zsmul_eq_mul,
        map_zsmul,map_zsmul,← adjust_coe,h,sub_self]
    have one := same_lift cont z zero 1
    change adjustLift c ((n:ℝ)*1)-(m:ℝ)*adjustLift c 1 = 0 at one
    rw [mul_one,lift_int,show adjustLift c 1 = 1 by simp [adjustLift,map_add,circleMk_one],
      mul_one,sub_eq_zero] at one
    have eq : n = m := by exact_mod_cast one
    refine ⟨eq,?_⟩
    have t := same_lift cont z zero (1/4)
    unfold d at t
    rw [← eq,show adjustLift c (1/4) = 1/4+c*(1/2) by
      rw [adjustLift,show (1:ℝ)/4+1/4 = 1/2 by norm_num,circleMk_norm_eq_abs (by norm_num)]
      norm_num,adjustLift] at t
    obtain ⟨l,r⟩ := bump_le c pc (circleMk ((n:ℝ)*(1/4)+(n:ℝ)*(1/4)))
    have j : 0 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 1 := by
      constructor
      · apply nonneg_of_mul_nonneg_left _ pc;linarith
      apply le_of_mul_le_mul_right _ pc;linarith
    have k : 0 ≤ n ∧ n ≤ 1 := by exact_mod_cast j
    omega
  rintro ⟨rfl,e|e⟩ x <;> simp [e,adjust]

theorem fragile_maps (ε : ℝ) (pos : 0 < ε) :
    ∃ e : S1 ≃ₜ S1, e 0 = 0 ∧
      (∀ x, e (x+circleMk (1/2)) = e x + circleMk (1/2)) ∧
      (∀ x y z, Direct (e x) (e y) (e z) ↔ Direct x y z) ∧
      (∀ x y, |dist (e x) (e y) - dist x y| < ε) ∧
      ∀ n m : ℤ, (∀ x, e (n • x) = m • e x) ↔ n = m ∧ (n = 0 ∨ n = 1) := by
  let c := min (ε/2) (1/4)
  have p : 0 < c := lt_min (by positivity) (by norm_num)
  have u : c < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have v : c < ε := (min_le_left _ _).trans_lt (by linarith)
  let : Fact ((0:ℝ)<1) := ⟨one_pos⟩
  let g := Equiv.ofBijective (adjust c) (adjust_bijective p u)
  let e : S1 ≃ₜ S1 := Continuous.homeoOfEquivCompactToT2 (f:=g) (adjust_cont c)
  exact ⟨e,by change adjust c 0 = 0; simp [adjust],preserves_opposite c,preserves_direct p u,
    fun x y => (adjust_small p x y).trans_lt v,only_zero_one p⟩

#print axioms only_zero_one
#print axioms fragile_maps
end Motion
