import Select
import CompactPath

/-! Produce a genuine path of constant distance on a compact patch.
The narrow band chosen at each scale can change with the scale. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

def patch (W : ℝ → ℝ → X) : Set X :=
  (fun p : ℝ × ℝ => W p.1 p.2) '' (unitSq ×ˢ unitSq)

lemma sheet_compact {W : ℝ → ℝ → X} (hw : Sheet W) : IsCompact (patch W) := by
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  apply Metric.continuousOn_iff.mpr
  intro p hp ε he
  refine ⟨ε/2, by linarith,?_⟩
  intro q hq d
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at d
  exact (hw _ hq.1 _ hp.1 _ hq.2 _ hp.2).trans_lt (by linarith [d.1,d.2])

theorem sweep {W : ℝ → ℝ → X} (hw : Sheet W) (a : X) {b η : ℝ} (he : 0 < η)
    (left : ∀ u ∈ unitSq, dist (W 0 u) a < b)
    (right : ∀ u ∈ unitSq, b+η ≤ dist (W 1 u) a)
    {B T : Set X} (hb : IsClosed B) (ht : IsClosed T)
    (low : ∀ s ∈ unitSq, |dist (W s 0) a - b| ≤ 2*η → W s 0 ∈ B)
    (high : ∀ s ∈ unitSq, W s 1 ∈ T) :
    ∃ f : ℝ → X, Continuous f ∧ (∀ t, f t ∈ patch W) ∧ f 0 ∈ B ∧ f 1 ∈ T ∧
      ∀ s t, dist (f s) a = dist (f t) a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/η)
  have pk : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk)
  have room : 6 < η*k := by linarith [(div_lt_iff₀ he).mp hk]
  apply compact_path (sheet_compact hw) a hb ht (show (0:ℝ) ≤ 8*k by positivity)
  intro ε hε
  have den : 0 < min η (ε/2) * k := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(min η (ε/2)*k))
  have pm : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm)
  let δ := 2/((k*m:ℕ):ℝ)
  have d : 0 < δ := by unfold δ; positivity
  have small : δ < min η (ε/2) := by
    unfold δ
    rw [Nat.cast_mul,div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ den).mp hm]
  obtain ⟨dη,dε⟩ := lt_min_iff.mp small
  obtain ⟨c,r,p,lo,up,price,⟨u,hu,bot⟩,⟨v,hv,top⟩,vals,near,step⟩ :=
    select_chain hw a pk pm room left right
  obtain ⟨f,f0,f1,values,lip⟩ := chain_approx d.le r p step
  refine ⟨f,?_,⟨?_,?_⟩,mem_iInter.mpr fun s => mem_iInter.mpr fun t => ?_⟩
  · intro t
    obtain ⟨i,e⟩ := values t
    obtain ⟨x,hx,y,hy,g⟩ := vals i
    exact ⟨(x,y),⟨hx,hy⟩,g.trans e.symm⟩
  · rw [f0,← bot]
    apply low _ hu
    rw [bot,abs_le]
    have h := abs_le.mp (near 0)
    constructor <;> linarith [h.1,h.2]
  · rw [f1,← top]
    exact high _ hv
  · constructor
    · apply (lip s t).trans
      exact add_le_add (mul_le_mul_of_nonneg_right price (abs_nonneg _)) (by linarith)
    obtain ⟨i,hi⟩ := values s
    obtain ⟨j,hj⟩ := values t
    change dist (f s) a - dist (f t) a ≤ ε
    rw [hi,hj]
    linarith [(abs_le.mp (near i)).2,(abs_le.mp (near j)).1]

#print axioms sweep
end Motion
