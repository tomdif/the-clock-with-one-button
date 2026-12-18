import Principles

/-! Compactness is a consequence. This file contains the shortest list of starting
hypotheses. The only scale convention is diameter one half. -/
open Set Metric CircleIntegerGeometry
noncomputable section
namespace Motion

variable {X : Type*} [MetricSpace X]

theorem finite_resolution (cap : Budget X) : TotallyBounded (univ : Set X) := by
  obtain ⟨V,c⟩ := cap
  rw [Metric.totallyBounded_iff]
  intro ε he
  by_contra! no
  let r := min (ε/3) (1/2)
  have rp : 0 < r := lt_min (by linarith) (by norm_num)
  have hb : r ≤ 1/2 := min_le_right _ _
  have hr : r ≤ ε/3 := min_le_left _ _
  have pack (n : ℕ) : ∃ (S U : Set X), S.Finite ∧ U ⊆ ⋃ x ∈ S, closedBall x r ∧
      (n:ℝ)*r ≤ V U := by
    induction n with
    | zero => exact ⟨∅,∅,finite_empty,empty_subset _,by simpa using c.base⟩
    | succ n ih =>
      obtain ⟨S,U,fin,sub,lo⟩ := ih
      have notall : ¬ univ ⊆ ⋃ x ∈ S, ball x ε := no S fin
      obtain ⟨y,_,out⟩ := Set.not_subset.mp notall
      have hd : Disjoint U (closedBall y r) := by
        apply Set.disjoint_left.mpr
        intro z hz hy
        obtain ⟨x,hx,heq⟩ := mem_iUnion₂.mp (sub hz)
        apply out
        refine mem_iUnion₂.mpr ⟨x,hx,mem_ball.mpr ?_⟩
        have tr := dist_triangle y z x
        rw [dist_comm y z] at tr
        linarith [mem_closedBall.mp heq, mem_closedBall.mp hy]
      refine ⟨insert y S,U ∪ closedBall y r,fin.insert _, ?_, ?_⟩
      · intro z hz
        rcases hz with h|h
        · obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp (sub h)
          exact mem_iUnion₂.mpr ⟨x,mem_insert_of_mem _ hx,m⟩
        exact mem_iUnion₂.mpr ⟨y,mem_insert _ _,h⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left lo _).trans (c.charge U y r rp hb hd)
  obtain ⟨n,hn⟩ := exists_nat_gt (V univ / r)
  obtain ⟨_,U,_,_,high⟩ := pack n
  exact (not_lt_of_ge (high.trans (c.mono (subset_univ U)))) ((div_lt_iff₀ rp).mp hn)

lemma pair_net (cap : Budget X) : TotallyBounded (univ : Set (X × X)) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨S,fin,cover⟩ := Metric.totallyBounded_iff.mp (finite_resolution cap) ε he
  refine ⟨S ×ˢ S, fin.prod fin, ?_⟩
  rintro ⟨x,y⟩ _
  obtain ⟨u,hu,xu⟩ := mem_iUnion₂.mp (cover (mem_univ x))
  obtain ⟨v,hv,yv⟩ := mem_iUnion₂.mp (cover (mem_univ y))
  exact mem_iUnion₂.mpr ⟨(u,v),⟨hu,hv⟩,mem_ball.mpr
    (by rw [Prod.dist_eq]; exact max_lt (mem_ball.mp xu) (mem_ball.mp yv))⟩

/-- A priori the metric need not be bounded or complete, nor attain its diameter. -/
theorem compact_forced [Nontrivial X] (tr : Travel X) (mob : Mobile X)
    (finite : ∃ B, Bound X B) : CompactSpace X := by
  obtain ⟨_, b⟩ := finite
  have cap := cost_of_packing b
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  have gt := local_gate x y ne tr cap
  obtain ⟨a,b,f,G,hf,fin,cov⟩ := tracks_of_net (pair_net cap) tr mob gt
  let C := fun g : X ≃ᵢ X => track (g a) (g b) (g ∘ f)
  have cover : ⋃ g ∈ G, C g = univ :=
    eq_univ_of_forall fun z => by
      obtain ⟨g,hg,hz⟩ := cov z
      exact mem_iUnion₂.mpr ⟨g,hg,hz⟩
  rw [← isCompact_univ_iff, ← cover]
  exact fin.isCompact_biUnion fun g _ =>
    isCompact_Icc.image_of_continuousOn (hf.move g).cont

theorem diameter_exists [Nontrivial X] (tr : Travel X) (mob : Mobile X)
    (finite : ∃ B, Bound X B) :
    ∃ a b : X, 0 < dist a b ∧ ∀ x y : X, dist x y ≤ dist a b := by
  let := compact_forced tr mob finite
  obtain ⟨⟨a,b⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set (X × X)).Nonempty)
    (continuous_fst.dist continuous_snd).continuousOn
  have bound (x y : X) : dist x y ≤ dist a b := hm (mem_univ (x,y))
  obtain ⟨u,v,h⟩ := exists_pair_ne X
  exact ⟨a,b,(dist_pos.mpr h).trans_le (bound u v),bound⟩

/-- Main normalized result. Compactness, an isometry class, a sharp packing
bound, and exactly one interpretation of the rules as ordered arithmetic. -/
theorem emergence (sc : Span X) (tr : Travel X) (mob : Mobile X)
    (finite : ∃ B, Bound X B) :
    CompactSpace X ∧ Nonempty (X ≃ᵢ S1) ∧ Bound X (1/2) ∧
    ∃! n : Rule X ≃ ℤ, Reads n ∧
      (∀ F, n F ≠ 0 → Nat.card (Erased F) = (n F).natAbs) ∧
      (∀ F G, Erased F ⊆ Erased G ↔ n F ∣ n G) ∧
      (∀ F G, Before F G ↔ n F ≤ n G) := by
  obtain ⟨a,b,hab⟩ := sc.2
  let : Nontrivial X := ⟨a,b,dist_pos.mp (by linarith)⟩
  let := compact_forced tr mob finite
  exact ⟨inferInstance, from_distances sc tr mob finite⟩

#print axioms finite_resolution
#print axioms compact_forced
#print axioms diameter_exists
#print axioms emergence
end Motion
