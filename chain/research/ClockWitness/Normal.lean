import Mathlib

/-! Explicit rational offset. No numerical quadrature. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ClockWitness

def call (s t : ℝ) : ℝ := ∫ z, max (s*z - t) 0 ∂gaussianReal 0 1

private theorem ceiling (z : ℝ) : gaussianPDFReal 0 1 z ≤ 2/5 := by
  have hr : (5:ℝ)/2 ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_d2]
  have h : 1 / Real.sqrt (2*Real.pi) ≤ 2/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [one_div] at h
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by have := sq_nonneg z; linarith))).trans h

private theorem tent (k : ℝ) (hk : 0 ≤ k) :
    (∫ z, max (k-|z|) 0 ∂gaussianReal 0 1) ≤ 2/5*k^2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul]
  have hs : ∀ z : ℝ, z ∉ Ioc (-k) k →
      gaussianPDFReal 0 1 z * max (k-|z|) 0 = 0 := by
    intro z hz
    have a : k ≤ |z| := by
      by_contra! b
      exact hz ⟨(abs_lt.mp b).1, (abs_lt.mp b).2.le⟩
    rw [max_eq_right (sub_nonpos.mpr a), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ z in Ioc (-k) k, (2:ℝ)/5 * (k-|z|) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z =>
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _))
        ((show Continuous (fun z : ℝ => (2:ℝ)/5 * (k-|z|)) by fun_prop).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self) ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -k) (b := k))] with z hz
      have a := sub_nonneg.mpr (abs_le.mpr ⟨hz.1.le,hz.2⟩)
      rw [max_eq_left a]
      exact mul_le_mul_of_nonneg_right (ceiling z) a
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -k ≤ k),
          ← intervalIntegral.integral_add_adjacent_intervals
            (a := -k) (b := 0) (c := k)
            (by exact (show Continuous (fun z : ℝ => k-|z|) by fun_prop).intervalIntegrable ..)
            (by exact (show Continuous (fun z : ℝ => k-|z|) by fun_prop).intervalIntegrable ..)]
      have left : (∫ z in -k..(0:ℝ), k-|z|) = ∫ z in -k..(0:ℝ), k+z := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le (by linarith : -k ≤ 0)] at hz
        simp [abs_of_nonpos hz.2]
      have right : (∫ z in (0:ℝ)..k, k-|z|) = ∫ z in (0:ℝ)..k, k-z := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hk] at hz
        simp [abs_of_nonneg hz.1]
      rw [left, right,
        intervalIntegral.integral_add intervalIntegrable_const ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable ..),
        intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable ..),
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        integral_id, integral_id]
      simp only [smul_eq_mul]
      ring

private theorem call_symm (s t : ℝ) (ht : 0 ≤ t) :
    t + 2*call s t = ∫ z, max |s*z| t ∂gaussianReal 0 1 := by
  have hi : Integrable (fun z : ℝ => s*z) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul s
  have flip : (∫ z, max (-(s*z) - t) 0 ∂gaussianReal 0 1) = call s t := by
    have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (s*z-t) 0)
      (by fun_prop) (by fun_prop)
    simpa [call, gaussianReal_map_neg] using h.symm
  have i1 : Integrable (fun z => max (s*z-t) 0) (gaussianReal 0 1) :=
    (hi.sub (integrable_const t)).sup (integrable_const 0)
  have i2 : Integrable (fun z => max (-(s*z)-t) 0) (gaussianReal 0 1) :=
    (hi.neg.sub (integrable_const t)).sup (integrable_const 0)
  have same : (fun z => max |s*z| t) =
      fun z => t + (max (s*z-t) 0 + max (-(s*z)-t) 0) := by
    funext z
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have isum : Integrable (fun z => max (s*z-t) 0 + max (-(s*z)-t) 0) (gaussianReal 0 1) := i1.add i2
  rw [same, integral_add (integrable_const t) isum, integral_add i1 i2, flip]
  simp [call, two_mul]

/-- At offset t = 2s/5 the excess in the range inequality is at least 26s/125. -/
theorem normalGap {s : ℝ} (hs : 0 ≤ s) :
    let t := 2*s/5
    26*s/125 ≤ 3*(0 + 2*call (2*s) 0)/2 + t - 3*(t + 2*call s t) := by
  intro t
  have ht : 0 ≤ t := by unfold t; positivity
  rw [call_symm _ _ le_rfl, call_symm _ _ ht]
  have hi : Integrable (fun z : ℝ => s*z) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul s
  have hi' : Integrable (fun z : ℝ => max ((2:ℝ)/5-|z|) 0) (gaussianReal 0 1) :=
    ((integrable_const _).sub ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs).sup
      (integrable_const 0)
  have a : (fun z : ℝ => max |2*s*z| 0) = fun z => 2 * |s*z| := by
    funext z
    rw [max_eq_left (abs_nonneg _), mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have b : (fun z : ℝ => max |s*z| t) =
      fun z => |s*z| + s * max ((2:ℝ)/5-|z|) 0 := by
    funext z
    rw [abs_mul, abs_of_nonneg hs, mul_max_of_nonneg _ _ hs]
    unfold t
    simp only [max_def]
    split_ifs <;> linarith
  rw [a, b, integral_const_mul, integral_add hi.abs (hi'.const_mul s), integral_const_mul]
  unfold t
  linarith only [mul_le_mul_of_nonneg_left (tent (2/5) (by norm_num)) hs]
end ClockWitness
#print axioms ClockWitness.normalGap
