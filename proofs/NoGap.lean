import Assembly
import OpenGap

/-! Reconstruct the whole metric circle from independent finite trials. -/
noncomputable section
open Set Metric CircleIntegerGeometry Filter Topology
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X}

theorem fills (h : Trials a b) (ne : a ≠ b) {f : X → S1}
    (d : ∀ x y, dist x y = 2*dist a b*dist (f x) (f y)) : DenseRange f := by
  intro w
  apply Metric.mem_closure_iff.mpr
  intro r pr
  by_contra! miss
  have away (x : X) : r ≤ dist (f x) w := by
    rw [dist_comm]
    exact miss (f x) (mem_range_self _)
  obtain ⟨g,proj,localize⟩ := gap_edges away
  let t := min r (1/8)
  have pt : 0 < t := lt_min pr (by norm_num)
  have tr : t ≤ r := min_le_left _ _
  have tb : t ≤ 1/8 := min_le_right _ _
  have pd := dist_pos.mpr ne
  let ε := dist a b*t/2
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨L,_⟩ := h ε pe ∅
  have step (i : ℕ) : |g (L.p i)-g (L.p (i+1))| < t/2 := by
    have small := (L.edge i).trans L.small
    rw [d] at small
    have shortD : dist (f (L.p i)) (f (L.p (i+1))) < t/2 := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*dist a b)
      unfold ε at small
      linarith [mul_pos pd pt]
    rw [localize _ _ (by linarith)]
    exact shortD
  let v := fun i => g (L.p i) - g (L.p (i+L.m))
  have close (i : ℕ) : |v i-v (i+1)| < t := by
    have l := abs_lt.mp (step i)
    have u := abs_lt.mp (step (i+L.m))
    unfold v
    rw [show i+1+L.m = i+L.m+1 by omega,abs_lt]
    constructor <;> linarith [l.1,l.2,u.1,u.2]
  have flip : v L.m = -v 0 := by
    unfold v
    rw [zero_add,← two_mul,show L.p (2*L.m) = L.p 0 from by simpa using L.loop 0,neg_sub]
  obtain ⟨i,small⟩ := cross_sign pt close flip
  have bad := (proj (L.p i) (L.p (i+L.m))).trans_lt small
  have opp := L.lower.2
  rw [← L.opposite i,d (L.p i)] at opp
  unfold ε at opp
  linarith [mul_lt_mul_of_pos_left bad pd, mul_le_mul_of_nonneg_left tb pd.le]

theorem complete_scale [CompleteSpace X] {f : X → S1} {C : ℝ} (pos : 0 < C)
    (dense : DenseRange f) (d : ∀ x y, dist x y = C*dist (f x) (f y)) :
    ∃ e : Similar X S1, e.unit = C ∧ (e.toHomeomorph : X → S1) = f := by
  have cont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨C*ε,mul_pos pos he,fun y hy => ?_⟩
    rwa [d,mul_lt_mul_iff_right₀ pos] at hy
  have inj : Function.Injective f := by
    intro x y e
    apply dist_eq_zero.mp
    rw [d,e,dist_self,mul_zero]
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨s,hs⟩ := sample_seq dense y
    have cs : CauchySeq s := by
      apply Metric.cauchySeq_iff.mpr
      intro ε he
      obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq (ε/C) (by positivity)
      refine ⟨n,fun i hi j hj => ?_⟩
      rw [d,mul_comm]
      exact (lt_div_iff₀ pos).mp (hn i hi j hj)
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cs
    exact ⟨x,tendsto_nhds_unique ((cont.tendsto x).comp hx) hs⟩
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have inv : Continuous e.symm := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨ε/C,div_pos he pos,fun y hy => ?_⟩
    have eq (z : S1) : f (e.symm z) = z := e.apply_symm_apply z
    rw [d,eq,eq,mul_comm]
    exact (lt_div_iff₀ pos).mp hy
  refine ⟨⟨⟨e,cont,inv⟩,C,pos,?_⟩,rfl,rfl⟩
  intro x y
  change dist (f x) (f y) = _
  rw [d,mul_div_cancel_left₀ _ pos.ne']

theorem finite_trials [CompleteSpace X] (h : Trials a b) (ne : a ≠ b) :
    (∃ e : Similar X S1, e.unit = 2*dist a b) ∧ Arithmetic X := by
  obtain ⟨f,d⟩ := assemble h
  have pos := dist_pos.mpr ne
  obtain ⟨e,eq,_⟩ := complete_scale (C:=2*dist a b) (by positivity) (fills h ne d) d
  exact ⟨⟨e,eq⟩,e.arithmetic circle_arithmetic⟩

#print axioms fills
#print axioms complete_scale
#print axioms finite_trials
end Motion
