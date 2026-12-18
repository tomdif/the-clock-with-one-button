import Synthesis

/-! Move the marks of a circle, keeping the origin and all opposite pairs.
Here we compare two calibrations on the very same set of locations. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

def adjust (c : ℝ) (x : S1) := x + circleMk (c * ‖x+x‖)

def adjustLift (c x : ℝ) := x + c * ‖circleMk (x+x)‖

lemma adjust_coe (c x : ℝ) : adjust c (circleMk x) = circleMk (adjustLift c x) := by
  rw [adjust,adjustLift,map_add,map_add]

lemma adjust_cont (c : ℝ) : Continuous (adjust c) := by
  have h : Continuous circleMk := AddCircle.continuous_mk' (1:ℝ)
  exact continuous_id.add (h.comp (continuous_const.mul (continuous_id.add continuous_id).norm))

lemma lift_cont (c : ℝ) : Continuous (adjustLift c) := by
  have h : Continuous circleMk := AddCircle.continuous_mk' (1:ℝ)
  exact continuous_id.add (continuous_const.mul (h.comp (continuous_id.add continuous_id)).norm)

lemma adjust_shift (c x : ℝ) : adjustLift c (x+1/2) = adjustLift c x + 1/2 := by
  unfold adjustLift
  rw [show x+1/2+(x+1/2) = (x+x)+1 by ring,map_add,circleMk_one,add_zero]
  ring

lemma bump_le (c : ℝ) (pc : 0 < c) (t : S1) : 0 ≤ c * ‖t‖ ∧ c * ‖t‖ ≤ c/2 := by
  have e := circle_span.1 t 0
  rw [dist_zero_right] at e
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left e pc.le]⟩

variable {c : ℝ}

theorem adjust_small (pc : 0 < c) (x y : S1) :
    |dist (adjust c x) (adjust c y) - dist x y| ≤ c := by
  have close (t : S1) : dist (adjust c t) t ≤ c/2 := by
    rw [adjust,dist_eq_norm,add_sub_cancel_left]
    have h := bump_le c pc (t+t)
    exact (circleMk_norm_le_abs _).trans ((abs_of_nonneg h.1).trans_le h.2)
  have l := dist_triangle4_left (adjust c x) (adjust c y) x y
  have r := dist_triangle4_right (adjust c x) (adjust c y) x y
  rw [abs_le]
  constructor <;> linarith [close x,close y]

theorem adjusted_order (pc : 0 < c) (sm : c < 1/2) : StrictMono (adjustLift c) := by
  intro x y h
  have l := abs_norm_sub_norm_le (circleMk (x+x)) (circleMk (y+y))
  rw [← map_sub] at l
  have k := l.trans (circleMk_norm_le_abs _)
  rw [abs_of_neg (by linarith : x+x-(y+y) < 0)] at k
  unfold adjustLift
  linarith [mul_lt_mul_of_pos_right sm (sub_pos.mpr h),
    mul_le_mul_of_nonneg_left (abs_le.mp k).2 pc.le]

theorem adjust_bijective (pc : 0 < c) (sm : c < 1/2) : Function.Bijective (adjust c) := by
  have mono := adjusted_order pc sm
  have base : adjustLift c 0 = 0 := by simp [adjustLift]
  have last : adjustLift c 1 = 1 := by simp [adjustLift,map_add,circleMk_one]
  have rep (x : S1) : ∃ u ∈ Ico (0:ℝ) 1, circleMk u = x := by
    obtain ⟨t,ht,e,_⟩ := coordinate 0 x
    rw [sub_zero] at e
    rcases ht.2.eq_or_lt with k|k
    · rw [k,circleMk_one] at e
      exact ⟨0,⟨le_rfl,zero_lt_one⟩,by rw [map_zero,e]⟩
    exact ⟨t,⟨ht.1,k⟩,e⟩
  constructor
  · intro x y
    obtain ⟨u,hu,rfl⟩ := rep x
    obtain ⟨v,hv,rfl⟩ := rep y
    rw [adjust_coe,adjust_coe,circleMk_eq_iff]
    rintro ⟨k,eq⟩
    have a : -1 < (k:ℝ) ∧ (k:ℝ) < 1 := by
      constructor <;> linarith [mono.monotone hu.1,mono hu.2,mono.monotone hv.1,mono hv.2]
    have z : (-1:ℤ) < k ∧ k < 1 := by exact_mod_cast a
    rw [show k=0 by omega,Int.cast_zero] at eq
    rw [mono.injective (sub_eq_zero.mp eq.symm)]
  intro y
  obtain ⟨v,hv,rfl⟩ := rep y
  obtain ⟨u,h⟩ := intermediate_value_univ 0 1 (lift_cont c)
    (show v ∈ Icc (adjustLift c 0) (adjustLift c 1) by rw [base,last];exact ⟨hv.1,hv.2.le⟩)
  exact ⟨circleMk u,by rw [adjust_coe,h]⟩

#print axioms adjust_small
#print axioms adjusted_order
#print axioms adjust_bijective
end Motion
