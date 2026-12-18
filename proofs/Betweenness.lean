import Recalibrate

/-! Even the complete ternary betweenness relation is blind to this change. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

def Direct (x y z : S1) := dist x y + dist y z = dist x z

lemma chart_direct {s t u : ℝ} (h : |s-t| ≤ 1/2) (k : |t-u| ≤ 1/2) :
    Direct (circleMk s) (circleMk t) (circleMk u) ↔
    ((t ≤ s ∧ u ≤ t) ∨ (s ≤ t ∧ t ≤ u)) ∧ |s-u| ≤ 1/2 := by
  have e : (|s-t|+|t-u| = |s-u|) ↔ ((t ≤ s ∧ u ≤ t) ∨ (s ≤ t ∧ t ≤ u)) := by
    have j := abs_add_eq_add_abs_iff (s-t) (t-u)
    rw [sub_add_sub_cancel,sub_nonneg,sub_nonneg,sub_nonpos,sub_nonpos] at j
    exact eq_comm.trans j
  rw [Direct,short _ _ h,short _ _ k]
  constructor
  · intro w
    have lb := abs_add_le (s-t) (t-u)
    rw [sub_add_sub_cancel] at lb
    have ub := circleMk_norm_le_abs (s-u)
    rw [map_sub,← dist_eq_norm] at ub
    exact ⟨e.mp (le_antisymm (w.trans_le ub) lb),lb.trans
      (w.trans_le (circle_span.1 _ _))⟩
  rintro ⟨l,p⟩
  exact (e.mpr l).trans (short _ _ p).symm

lemma lift_short {c : ℝ} (pc : 0 < c) (sm : c < 1/2) (s t : ℝ) :
    |adjustLift c s-adjustLift c t| ≤ 1/2 ↔ |s-t| ≤ 1/2 := by
  have l := adjusted_order pc sm
  rw [abs_sub_le_iff,abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add',
    ← adjust_shift,← adjust_shift,l.le_iff_le,l.le_iff_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem preserves_direct {c : ℝ} (pc : 0 < c) (sm : c < 1/2) (x y z : S1) :
    Direct (adjust c x) (adjust c y) (adjust c z) ↔ Direct x y z := by
  obtain ⟨t,_,eq⟩ := lift_small y
  obtain ⟨r,hr,er⟩ := lift_small (x-y)
  obtain ⟨q,hq,eq'⟩ := lift_small (z-y)
  let s := r+t
  let u := q+t
  have es : circleMk s = x := by unfold s; rw [map_add,eq,er,sub_add_cancel]
  have eu : circleMk u = z := by unfold u; rw [map_add,eq,eq',sub_add_cancel]
  have h : |s-t| ≤ 1/2 := by simpa [s] using hr
  have k : |t-u| ≤ 1/2 := by rw [abs_sub_comm];simpa [u] using hq
  rw [← es,← eu,← eq,adjust_coe,adjust_coe,adjust_coe,
    chart_direct ((lift_short pc sm _ _).mpr h) ((lift_short pc sm _ _).mpr k),
    chart_direct h k,lift_short pc sm]
  simp only [(adjusted_order pc sm).le_iff_le]

theorem preserves_opposite (c : ℝ) (x : S1) :
    adjust c (x+circleMk (1/2)) = adjust c x + circleMk (1/2) := by
  obtain ⟨t,_,rfl⟩ := lift_small x
  rw [← map_add,adjust_coe,adjust_coe,adjust_shift,map_add]

#print axioms preserves_direct
#print axioms preserves_opposite
end Motion
