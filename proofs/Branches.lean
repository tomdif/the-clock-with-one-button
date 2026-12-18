import Interior
import Emergence

/-! Local thinness, the compact branch and an exact arithmetic consequence. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

lemma short_leg [Nontrivial X] (tr : Travel X) :
    ∃ (a b : X) (f : ℝ → X), Leg a b f ∧ 0 < dist a b ∧ dist a b ≤ 1 := by
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  obtain ⟨g,hg⟩ := tr x y
  have pos := dist_pos.mpr ne
  let d := min (dist x y) 1
  have e : dist x (g d) = d := by
    rw [dist_comm]
    exact hg.left ⟨(lt_min pos one_pos).le,min_le_left _ _⟩
  obtain ⟨f,hf⟩ := tr x (g d)
  exact ⟨x,g d,f,hf,by rw [e]; exact lt_min pos one_pos, by rw [e]; exact min_le_right _ _⟩

theorem thin_of_composition [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X) :
    Thin X := by
  have mob := mobile_parallel h (parallel_of_compose h cl)
  obtain ⟨a,b,f,hf,pos,ub⟩ := short_leg tr
  let z := f (dist a b/2)
  obtain ⟨ε,he,inside⟩ := interior_ball h cl tr hf pos ub
  change ball z ε ⊆ track a b f at inside
  obtain ⟨s, hs, es⟩ := inside (mem_ball_self he)
  refine ⟨ε, he, ?_⟩
  intro x u v w hu hv hw
  obtain ⟨k, hk⟩ := mob x z
  have pair (y : X) (e : dist y x = dist u x) :
      k y = f (s - dist u x) ∨ k y = f (s + dist u x) := by
    have mem : k y ∈ ball z ε := by
      rwa [mem_ball, ← hk, k.dist_eq, e]
    obtain ⟨t, ht, et⟩ := inside mem
    have d := hf.exactDist t ht s hs
    rw [es, et, ← hk, k.dist_eq, e] at d
    rcases le_total t s with h | h
    · rw [abs_of_nonpos (by linarith)] at d
      left
      rwa [show s - dist u x = t by linarith, eq_comm]
    · rw [abs_of_nonneg (by linarith)] at d
      right
      rwa [show s + dist u x = t by linarith, eq_comm]
  have H (i j : X) (e : k i = k j) := k.injective e
  rcases pair u rfl with p|p <;> rcases pair v hv with q|q <;>
    rcases pair w hw with l|l <;> first
      | exact Or.inl (H u v (p.trans q.symm))
      | exact Or.inr (Or.inl (H u w (p.trans l.symm)))
      | exact Or.inr (Or.inr (H v w (q.trans l.symm)))


def FiniteSpan (X : Type*) [MetricSpace X] := ∃ L : ℝ, ∀ x y : X, dist x y ≤ L

lemma action_cont (h : Reach X) (p : Parallel X) (a : X) :
    Continuous (fun v : X × X => (slide h a v.1).val v.2) := by
  apply Metric.continuous_iff.mpr
  intro v ε he
  obtain ⟨δ,hd,step⟩ := Metric.continuous_iff.mp (slide h a v.1).property.1 v.2
    (ε/2) (by linarith)
  refine ⟨min (ε/2) δ,lt_min (by linarith) hd,?_⟩
  intro w hw
  rw [Prod.dist_eq] at hw
  have l := (max_lt_iff.mp (lt_min_iff.mp hw).1).1
  have r := step w.2 (max_lt_iff.mp (lt_min_iff.mp hw).2).2
  apply (dist_triangle _ ((slide h a v.1).val w.2) _).trans_lt
  rw [p _ _ w.2 a,slide_to,slide_to]
  exact (add_lt_add l r).trans_eq (add_halves ε)

lemma bigger_ball (tr : Travel X) (h : Reach X) (p : Parallel X) (a : X)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (cr : IsCompact (closedBall a r))
    (cs : IsCompact (closedBall a s)) : IsCompact (closedBall a (r+s)) := by
  apply ((cr.prod cs).image (action_cont h p a)).of_isClosed_subset isClosed_closedBall
  intro y hy
  obtain ⟨f,hf⟩ := tr a y
  let t := min s (dist a y)
  have ht : t ∈ Icc 0 (dist a y) := ⟨le_min hs dist_nonneg,min_le_right _ _⟩
  let u := slide h (f t) y
  have m : dist (u.val a) a ≤ r := by
    unfold u
    rw [slide_dist,dist_comm,hf.right ht]
    rw [mem_closedBall,dist_comm] at hy
    unfold t
    rcases le_total s (dist a y) with l|l
    · rw [min_eq_left l]; linarith
    rw [min_eq_right l]; linarith
  have m' : dist (f t) a ≤ s := (hf.left ht).trans_le (min_le_left _ _)
  refine ⟨(u.val a,f t),⟨mem_closedBall.mpr m,mem_closedBall.mpr m'⟩,?_⟩
  exact (move_point p _ u (slide_to h a _) (f t)).trans (slide_to _ _ _)

theorem compact_of_composition [Nontrivial X] (tr : Travel X) (h : Reach X)
    (cl : Compose X) (fin : FiniteSpan X) : CompactSpace X := by
  obtain ⟨a,b,f,hf,pos,ub⟩ := short_leg tr
  let z := f (dist a b/2)
  obtain ⟨ε,he,inside⟩ := interior_ball h cl tr hf pos ub
  let r := ε/2
  have rp : 0 < r := by unfold r; positivity
  have base : IsCompact (closedBall z r) := by
    have compact : IsCompact (track a b f) := isCompact_Icc.image_of_continuousOn hf.cont
    exact compact.of_isClosed_subset isClosed_closedBall
      ((closedBall_subset_ball (by unfold r; linarith)).trans inside)
  have all (n : ℕ) : IsCompact (closedBall z (n*r)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact bigger_ball tr h (parallel_of_compose h cl) z (by positivity) rp.le ih base
  obtain ⟨L,le⟩ := fin
  obtain ⟨n,hn⟩ := exists_nat_gt (L/r)
  rw [← isCompact_univ_iff]
  exact (all n).of_isClosed_subset isClosed_univ fun x _ =>
    mem_closedBall.mpr ((le x z).trans ((div_lt_iff₀ rp).mp hn).le)

theorem normalized_circle (sc : Span X) (tr : Travel X) (h : Reach X) (cl : Compose X) :
    Nonempty (X ≃ᵢ S1) := by
  obtain ⟨B,a,b,D⟩ := sc
  let : Nontrivial X := ⟨a,b,dist_pos.mp (by linarith)⟩
  obtain ⟨f,hf⟩ := tr a b
  have th := thin_of_composition tr h cl
  have e := chart_isometry tr th B D hf
  have surj := chart_onto tr (mobile_parallel h (parallel_of_compose h cl)) th B D hf
  exact ⟨⟨Equiv.ofBijective _ ⟨e.injective,surj⟩, e⟩⟩

/-- All conclusions obtained earlier from the packing bound now follow from
composition of shifts and reachability in place of packing and mobility. -/
theorem automatic_arithmetic (sc : Span X) (tr : Travel X) (h : Reach X) (cl : Compose X) :
    CompactSpace X ∧ Nonempty (X ≃ᵢ S1) ∧ Bound X (1/2) ∧
    ∃! n : Rule X ≃ ℤ, Reads n ∧
      (∀ F, n F ≠ 0 → Nat.card (Erased F) = (n F).natAbs) ∧
      (∀ F G, Erased F ⊆ Erased G ↔ n F ∣ n G) ∧
      (∀ F G, Before F G ↔ n F ≤ n G) := by
  obtain ⟨e⟩ := normalized_circle sc tr h cl
  exact emergence sc tr (mobile_parallel h (parallel_of_compose h cl))
    ⟨1/2,fun _ _ h => minimum_circle _ _ (transport e h)⟩

#print axioms thin_of_composition
#print axioms compact_of_composition
#print axioms normalized_circle
#print axioms automatic_arithmetic
end Motion
