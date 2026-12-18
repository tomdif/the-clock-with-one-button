import Sweep

/-! A rectifiable level crossing, here used only through continuity.
The third coordinate allows a scalar function to serve as a distance. -/
noncomputable section
open Set Metric
namespace Motion

def graphSq (g : ℝ → ℝ → ℝ) (s u : ℝ) : ℝ × ℝ × ℝ := (s,u,2 + g s u)

lemma graph_dist {g : ℝ → ℝ → ℝ} {s u : ℝ} (hs : s ∈ unitSq) (hu : u ∈ unitSq)
    (h : 0 ≤ g s u) : dist (graphSq g s u) (0,0,0) = 2 + g s u := by
  simp only [graphSq,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hs.1,
    abs_of_nonneg hu.1,abs_of_nonneg (show 0 ≤ 2+g s u by linarith)]
  rw [max_eq_right (show u ≤ 2 + g s u by linarith [hu.2]),max_eq_right (by linarith [hs.2])]

/-- A nonnegative Lipschitz function separating the left and right edges
has a continuous level crossing from bottom to top near the lower threshold. -/
theorem level_crossing (g : ℝ → ℝ → ℝ)
    (pos : ∀ s u, 0 ≤ g s u)
    (lip : ∀ s ∈ unitSq, ∀ t ∈ unitSq, ∀ u ∈ unitSq, ∀ v ∈ unitSq,
      |g s u - g t v| ≤ |s-t|+|u-v|) {b η : ℝ} (he : 0 < η)
    (left : ∀ u ∈ unitSq, g 0 u < b)
    (right : ∀ u ∈ unitSq, b+η ≤ g 1 u) :
    ∃ s u : ℝ → ℝ, Continuous s ∧ Continuous u ∧ (∀ i, s i ∈ unitSq) ∧
      (∀ i, u i ∈ unitSq) ∧ u 0 = 0 ∧ u 1 = 1 ∧ |g (s 0) 0 - b| ≤ 2*η ∧
      ∀ i j, g (s i) (u i) = g (s j) (u j) := by
  let W := graphSq g
  let a : ℝ × ℝ × ℝ := (0,0,0)
  have hw : Sheet W := by
    intro s hs t ht u hu v hv
    simp only [W,graphSq,Prod.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _))
      (max_le (le_add_of_nonneg_left (abs_nonneg _)) (lip _ hs _ ht _ hu _ hv))
  have rad (s : ℝ) (hs : s ∈ unitSq) (u : ℝ) (hu : u ∈ unitSq) :
      dist (W s u) a = 2 + g s u := graph_dist hs hu (pos _ _)
  have z : 0 ∈ unitSq := ⟨le_rfl,zero_le_one⟩
  have o : 1 ∈ unitSq := ⟨zero_le_one,le_rfl⟩
  have l (u : ℝ) (hu : u ∈ unitSq) : dist (W 0 u) a < 2+b := by
    rw [rad _ z _ hu]
    linarith [left u hu]
  have r (u : ℝ) (hu : u ∈ unitSq) : 2+b+η ≤ dist (W 1 u) a := by
    rw [rad _ o _ hu]
    linarith [right u hu]
  let B := {p : ℝ × ℝ × ℝ | p.2.1 = 0} ∩ {p | |dist p a - (2+b)| ≤ 2*η}
  let T := {p : ℝ × ℝ × ℝ | p.2.1 = 1}
  have hb : IsClosed B := (isClosed_eq continuous_snd.fst continuous_const).inter
    (isClosed_le (((continuous_id.dist continuous_const).sub continuous_const).abs) continuous_const)
  have ht : IsClosed T := isClosed_eq continuous_snd.fst continuous_const
  obtain ⟨f,cont,patches,⟨f0,bd⟩,f1,constant⟩ := sweep hw a he l r hb ht
    (fun _ _ e => ⟨rfl,e⟩) (fun _ _ => rfl)
  have vals (i : ℝ) : (f i).1 ∈ unitSq ∧ (f i).2.1 ∈ unitSq ∧
      dist (f i) a = 2 + g (f i).1 (f i).2.1 := by
    obtain ⟨⟨s,u⟩,⟨hs,hu⟩,eq⟩ := patches i
    rw [← eq]
    exact ⟨hs,hu,rad s hs u hu⟩
  change (f 0).2.1 = 0 at f0
  refine ⟨_,_,cont.fst,cont.snd.fst,fun i => (vals i).1,fun i => (vals i).2.1,f0,f1,?_,?_⟩
  · change |dist (f 0) a - (2+b)| ≤ 2*η at bd
    rwa [(vals 0).2.2,f0,add_sub_add_left_eq_sub] at bd
  intro i j
  have e := constant i j
  rw [(vals i).2.2,(vals j).2.2] at e
  exact add_left_cancel e

#print axioms level_crossing
end Motion
