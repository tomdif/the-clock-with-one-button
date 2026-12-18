import Betweenness

/-! A general quantitative rigidity theorem. Even a continuous displacement
which folds or collapses intervals is allowed. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

def moved (b : S1 → ℝ) (x : S1) := x + circleMk (b x)

def defect (b : S1 → ℝ) (n : ℤ) (x : S1) := b (n • x) - (n:ℝ)*b x

lemma defect_eq (b : S1 → ℝ) (n : ℤ) (x : S1) :
    moved b (n • x) - n • moved b x = circleMk (defect b n x) := by
  rw [moved,moved,smul_add,defect,map_sub,← zsmul_eq_mul,map_zsmul]
  abel

lemma absolute_range {b : S1 → ℝ} (h : Continuous b) (z : b 0 = 0) (n : ℤ)
    (x : S1) {t : ℝ} (pos : 0 ≤ t) (hi : t ≤ |defect b n x|) :
    ∃ y, |defect b n y| = t := by
  have c : Continuous (fun u => |defect b n u|) := by
    unfold defect
    exact ((h.comp (endOfInt n).continuous).sub (continuous_const.mul h)).abs
  exact intermediate_value_univ 0 x c
    (show t ∈ Icc |defect b n 0| |defect b n x| from ⟨by simpa [defect,z] using pos,hi⟩)

/-- At least this much disagreement occurs somewhere. When the lower
bound reaches a half turn the two images are antipodal. -/
theorem amplification {b : S1 → ℝ} (h : Continuous b) (z : b 0 = 0)
    {L : ℝ} (peak : ∃ x, |b x| = L) (cap : ∀ x, |b x| ≤ L) (n : ℤ) (big : 1 ≤ |(n:ℝ)|) :
    ∃ x : S1, dist (moved b (n • x)) (n • moved b x) = min (1/2) ((|(n:ℝ)|-1)*L) := by
  obtain ⟨x,hx⟩ := peak
  have pl : 0 ≤ L := hx ▸ abs_nonneg _
  have hi : (|(n:ℝ)|-1)*L ≤ |defect b n x| := by
    have tr := abs_sub_abs_le_abs_sub ((n:ℝ)*b x) (b (n • x))
    rw [abs_mul,hx,abs_sub_comm] at tr
    unfold defect
    linarith [cap (n • x)]
  let t := min (1/2) ((|(n:ℝ)|-1)*L)
  have p : 0 ≤ t := le_min (by norm_num) (mul_nonneg (sub_nonneg.mpr big) pl)
  obtain ⟨y,hy⟩ := absolute_range h z n x p ((min_le_right _ _).trans hi)
  refine ⟨y,?_⟩
  rw [dist_eq_norm,defect_eq,circleMk_norm_eq_abs (hy.trans_le (min_le_left _ _)),hy]

theorem amplification_upper (b : S1 → ℝ) {L : ℝ} (cap : ∀ x, |b x| ≤ L)
    (n : ℤ) (x : S1) :
    dist (moved b (n • x)) (n • moved b x) ≤ min (1/2) ((|(n:ℝ)|+1)*L) := by
  refine le_min (circle_span.1 _ _) ?_
  rw [dist_eq_norm,defect_eq]
  apply (circleMk_norm_le_abs _).trans
  unfold defect
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [cap (n • x),mul_le_mul_of_nonneg_left (cap x) (abs_nonneg (n:ℝ))]

/-- One operation, observed everywhere with error below a half turn,
controls the entire calibration. -/
theorem one_power_bound {b : S1 → ℝ} (h : Continuous b) (z : b 0 = 0)
    {n : ℤ} (big : 1 < |(n:ℝ)|) {η : ℝ} (small : η < 1/2)
    (agree : ∀ x : S1, dist (moved b (n • x)) (n • moved b x) ≤ η) (u : S1) :
    |b u| ≤ η / (|(n:ℝ)|-1) := by
  let : Fact ((0:ℝ)<1) := ⟨one_pos⟩
  obtain ⟨v,_,top⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.abs.continuousOn
  have cap (x) : |b x| ≤ |b v| := top (mem_univ x)
  obtain ⟨x,e⟩ := amplification h z ⟨v,rfl⟩ cap n big.le
  have l := (min_le_iff.mp (e.symm.trans_le (agree x))).resolve_left small.not_ge
  exact (cap u).trans ((le_div_iff₀ (by linarith : 0 < |(n:ℝ)|-1)).mpr
    (by rw [mul_comm];exact l))

theorem doubling_determines {b : S1 → ℝ} (h : Continuous b) (z : b 0 = 0)
    (agree : ∀ x : S1, moved b (x+x) = moved b x + moved b x) :
    ∀ x, moved b x = x := by
  intro x
  have a (y : S1) : dist (moved b ((2:ℤ) • y)) ((2:ℤ) • moved b y) ≤ 0 := by
    rw [two_zsmul,two_zsmul,agree,dist_self]
  have l := one_power_bound h z (n:=2) (by norm_num) (by norm_num : (0:ℝ)<1/2) a x
  rw [zero_div] at l
  simp [moved,abs_nonpos_iff.mp l]

#print axioms amplification
#print axioms amplification_upper
#print axioms one_power_bound
#print axioms doubling_determines
end Motion
