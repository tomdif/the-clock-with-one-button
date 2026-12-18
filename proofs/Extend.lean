import Compose

/-! Extend distance-compatible calculations from a dense table. -/
noncomputable section
open Set Metric Filter Topology
namespace Motion

variable {X A : Type*} [MetricSpace X] {p : A → X}

lemma sample_seq (hp : DenseRange p) (x : X) :
    ∃ i : ℕ → A, Tendsto (fun n => p (i n)) atTop (𝓝 x) := by
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp (hp x)
  choose f hf using (fun n => show ∃ a, p a = u n from hu n)
  exact ⟨f,by simpa only [hf] using t⟩

def Joint (f : X → X → X) : Prop := Continuous (fun q : X × X => f q.1 q.2)

lemma Joint.subst {f : X → X → X} (hf : Joint f)
    {Y : Type*} [TopologicalSpace Y] {g h : Y → X} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun y => f (g y) (h y)) :=
  Continuous.comp hf (hg.prodMk hh)

theorem extend_table [CompleteSpace X] (hp : DenseRange p) (q : A → A → X)
    (lip : ∀ i j k l, dist (q i j) (q k l) ≤ dist (p i) (p k) + dist (p j) (p l)) :
    ∃ f : X → X → X, Joint f ∧ ∀ i j, f (p i) (p j) = q i j := by
  choose i hi using sample_seq hp
  have lim (x y : X) : ∃ z, Tendsto (fun n => q (i x n) (i y n)) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp (hi x).cauchySeq (ε/2) (by linarith)
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp (hi y).cauchySeq (ε/2) (by linarith)
    refine ⟨max m n,?_⟩
    intro r hr s hs
    exact (lip _ _ _ _).trans_lt ((add_lt_add
      (hm r ((le_max_left _ _).trans hr) s ((le_max_left _ _).trans hs))
      (hn r ((le_max_right _ _).trans hr) s ((le_max_right _ _).trans hs))).trans_eq
        (add_halves _))
  choose f hf using lim
  refine ⟨f,?_,?_⟩
  · have l (x y u v : X) : dist (f x y) (f u v) ≤ dist x u + dist y v :=
      le_of_tendsto_of_tendsto' ((hf x y).dist (hf u v))
        (((hi x).dist (hi u)).add ((hi y).dist (hi v))) (fun _ => lip _ _ _ _)
    apply Metric.continuous_iff.mpr
    intro a ε e
    refine ⟨ε/2,by linarith,?_⟩
    intro b hb
    rw [Prod.dist_eq,max_lt_iff] at hb
    exact (l _ _ _ _).trans_lt ((add_lt_add hb.1 hb.2).trans_eq (add_halves _))
  intro r s
  have d : dist (f (p r) (p s)) (q r s) ≤ dist (p r) (p r) + dist (p s) (p s) :=
    le_of_tendsto_of_tendsto' ((hf (p r) (p s)).dist tendsto_const_nhds)
      (((hi (p r)).dist tendsto_const_nhds).add ((hi (p s)).dist tendsto_const_nhds))
        (fun _ => lip _ _ r s)
  rw [dist_self,dist_self,add_zero] at d
  exact dist_eq_zero.mp (le_antisymm d dist_nonneg)

#print axioms extend_table
end Motion
