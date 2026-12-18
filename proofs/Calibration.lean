import Amplification
import Doubling

/-! Recover distance from the doubling table. The homeomorphism need not
be marked, orientation preserving, or known to respect opposite points. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

lemma no_extra_turn {f : S1 → S1} (inj : Function.Injective f) {L : ℝ → ℝ}
    (c : Continuous L) (eq : ∀ t, circleMk (L t) = f (circleMk t)) :
    |L 1 - L 0| ≤ 1 := by
  by_contra! large
  let g := fun t => |L t - L 0|
  have h : Continuous g := (c.sub continuous_const).abs
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one h.continuousOn
    (show (1:ℝ) ∈ Icc (g 0) (g 1) from ⟨by simp [g],large.le⟩)
  change |L t - L 0| = 1 at e
  have k : circleMk (L t) = circleMk (L 0) := by
    apply (circleMk_eq_iff _ _).mpr
    rcases le_total 0 (L t-L 0) with u|u
    · rw [abs_of_nonneg u] at e
      exact ⟨1,by simpa using e.symm⟩
    rw [abs_of_nonpos u] at e
    exact ⟨-1,by push_cast;linarith⟩
  rw [eq,eq] at k
  obtain ⟨m,j⟩ := (circleMk_eq_iff _ _).mp (inj k)
  rw [sub_zero] at j
  obtain ⟨l,r⟩ := ht
  rw [← j] at l r
  have v : 0 ≤ m ∧ m ≤ 1 := by exact_mod_cast And.intro l r
  rcases (by omega : m = 0 ∨ m = 1) with p|p
  · rw [p,Int.cast_zero] at j
    rw [← j,sub_self,abs_zero] at e
    norm_num at e
  rw [p,Int.cast_one] at j
  rw [← j] at e
  linarith

theorem calibrated_sign (e : S1 ≃ₜ S1) {η : ℝ} (s : η < 1/2)
    (h : DoubleError e η) : Tracks e η 1 ∨ Tracks e η (-1) := by
  obtain ⟨n,r,_⟩ := doubling_test e.continuous s h
  obtain ⟨L,m,c,start,eq,per⟩ := winding_lift e.continuous
  have bound := no_extra_turn e.injective c eq
  have k := per 0
  rw [zero_add] at k
  have j := lift_near c start eq s r
  have l := j 0
  have u := j 1
  rw [mul_zero,sub_zero] at l
  rw [mul_one] at u
  obtain ⟨p,q⟩ := abs_le.mp bound
  obtain ⟨l1,l2⟩ := abs_le.mp l
  obtain ⟨u1,u2⟩ := abs_le.mp u
  have N : (-2:ℝ) < (n:ℝ) ∧ (n:ℝ) < 2 := by constructor <;> linarith
  have a : (-2:ℤ) < n ∧ n < 2 := by exact_mod_cast N
  have nz : n ≠ 0 := by
    intro t
    obtain ⟨x,hx⟩ := e.surjective (circleMk (1/2))
    have z := r x
    rw [t,zero_smul,hx,dist_zero_right,circleMk_norm_eq_abs (by norm_num),
      abs_of_pos (by norm_num : 0 < (1:ℝ)/2)] at z
    exact s.not_ge z
  rcases (by omega : n = 1 ∨ n = -1) with k|k
  · left;exact k ▸ r
  right;exact k ▸ r

theorem calibration_error (e : S1 ≃ₜ S1) {η : ℝ} (s : η < 1/2) (h : DoubleError e η)
    (x y : S1) : |dist (e x) (e y) - dist x y| ≤ 2*η := by
  obtain ⟨n,r,iso⟩ : ∃ n, Tracks e η n ∧ dist (n • x) (n • y) = dist x y := by
    rcases calibrated_sign e s h with a|a
    · exact ⟨1,a,by simp⟩
    exact ⟨-1,a,by simp⟩
  have l := dist_triangle4_left (e x) (e y) (n • x) (n • y)
  have u := dist_triangle4_right (e x) (e y) (n • x) (n • y)
  rw [abs_le]
  constructor <;> linarith [r x,r y]

theorem doubling_fixes_ruler (e : S1 ≃ₜ S1) (h : ∀ x, e (x+x) = e x + e x) :
    Isometry e := by
  apply Isometry.of_dist_eq
  intro x y
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by
    simpa only [mul_zero] using calibration_error e (by norm_num : (0:ℝ)<1/2)
      (fun u => by rw [h,dist_self]) x y))

theorem antipodal_failure {c : ℝ} (pc : 0 < c) (n : ℤ)
    (large : 1 ≤ (|(n:ℝ)|-1)*c) :
    ∃ x : S1, dist (adjust c (n • x)) (n • adjust c x) = 1/2 := by
  let b : S1 → ℝ := fun x => c * ‖x+x‖
  have cont : Continuous b := continuous_const.mul (continuous_id.add continuous_id).norm
  have cap (x) : |b x| ≤ c/2 := by
    obtain ⟨l,r⟩ := bump_le c pc (x+x)
    exact (abs_of_nonneg l).trans_le r
  have peak : ∃ x, |b x| = c/2 := by
    refine ⟨circleMk (1/4),?_⟩
    unfold b
    rw [← map_add,show (1:ℝ)/4+1/4 = 1/2 by norm_num,
      circleMk_norm_eq_abs (by norm_num),abs_of_pos (by positivity),
      abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
    ring
  have big : 1 ≤ |(n:ℝ)| := by
    by_contra! fail
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr fail) pc]
  obtain ⟨x,e⟩ := amplification cont (by simp [b]) peak cap n big
  rw [min_eq_left (by linarith)] at e
  exact ⟨x,e⟩

#print axioms calibrated_sign
#print axioms calibration_error
#print axioms doubling_fixes_ruler
#print axioms antipodal_failure
end Motion
