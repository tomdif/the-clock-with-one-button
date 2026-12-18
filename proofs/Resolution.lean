import Local

/-! Detect a bottleneck from the cost of disjoint balls. -/
open Metric Set
noncomputable section
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X} {f : ℝ → X}

/-- An isolated reading on one intermediate distance shell suffices. -/
theorem isolated_gate (h : Leg a b f) {t : ℝ} (ht : t ∈ Ioo 0 (dist a b))
    {ρ : ℝ} (hp : 0 < ρ)
    (iso : ∀ y : X, dist y a = t → dist y (f t) < ρ → y = f t) : Gate X := by
  obtain ⟨ht0,htd⟩ := ht
  obtain ⟨r,hr,lim⟩ := exists_between
    (lt_min (lt_min ht0 (sub_pos.mpr htd)) (show 0 < ρ/10 by linarith))
  rw [lt_min_iff, lt_min_iff] at lim
  obtain ⟨⟨hr0,hrd⟩,hrp⟩ := lim
  have low : t-r ∈ Icc 0 (dist a b) := by constructor <;> linarith
  have top : t+r ∈ Icc 0 (dist a b) := by constructor <;> linarith
  refine ⟨f (t-r),f (t+r),f t,r/2, by linarith, ?_⟩
  intro p q hl hu g hg
  have lp := dist_triangle p (f (t-r)) a
  rw [h.left low] at lp
  have uq := dist_triangle (f (t+r)) q a
  rw [h.left top, dist_comm _ q] at uq
  have co : ContinuousOn (fun z => dist (g z) a) (Icc 0 (dist p q)) :=
    (continuous_id.dist (continuous_const (y := a))).comp_continuousOn hg.cont
  have between : t ∈ Icc (dist (g 0) a) (dist (g (dist p q)) a) := by
    rw [hg.start, hg.finish]
    constructor <;> linarith
  obtain ⟨s, hs, es⟩ := intermediate_value_Icc dist_nonneg co between
  refine ⟨s,hs,iso (g s) es ?_⟩
  have u := dist_triangle (g s) p (f t)
  have v := dist_triangle p (f (t-r)) (f t)
  have w := dist_triangle p (f (t-r)) q
  have z := dist_triangle (f (t-r)) (f (t+r)) q
  rw [hg.left hs] at u
  rw [h.exactDist _ low _ ⟨ht0.le,htd.le⟩, abs_of_nonpos (by linarith)] at v
  rw [h.exactDist _ low _ top, abs_of_nonpos (by linarith), dist_comm (f (t+r)) q] at z
  linarith [hs.2]

/-- Bounded capacity with a linear lower cost. No sigma-additivity is used. -/
structure Cost (V : Set X → ℝ) : Prop where
  base : 0 ≤ V ∅
  mono : Monotone V
  charge : ∀ (S : Set X) (x : X) (r : ℝ), 0 < r → r ≤ 1/2 →
    Disjoint S (closedBall x r) → V S + r ≤ V (S ∪ closedBall x r)

def Budget (X : Type*) [MetricSpace X] : Prop := ∃ V : Set X → ℝ, Cost V

/-- An elementary one-sided slope estimate for a bounded nondecreasing function. -/
theorem slow_shell (A : ℝ → ℝ) (mono : Monotone A) (nn : ∀ t, 0 ≤ A t)
    {D : ℝ} (D0 : 0 < D) :
    ∃ (t M : ℝ), t ∈ Ioo 0 D ∧ 0 < M ∧
      ∀ d : ℝ, 0 < d → d < t → A t < A (t-d) + M*d := by
  let M := (A D + 1) / (D/2)
  have pos : 0 < M := div_pos (by linarith [nn D]) (by linarith)
  let B := {t : ℝ | 0 ≤ t ∧ A t + 1 ≤ M*t}
  have mem : D/2 ∈ B := by
    refine ⟨by linarith, ?_⟩
    unfold M
    rw [div_mul_cancel₀ _ (by linarith)]
    linarith [mono (show D/2 ≤ D by linarith)]
  have bd : BddBelow B := ⟨0,fun _ h => h.1⟩
  let t := sInf B
  have t0 : 0 ≤ t := le_csInf ⟨_,mem⟩ (fun _ h => h.1)
  have l : A t + 1 ≤ M*t := by
    rw [mul_comm, ← div_le_iff₀ pos]
    apply le_csInf ⟨_,mem⟩
    intro x hx
    rw [div_le_iff₀ pos, mul_comm]
    exact (add_le_add_left (mono (csInf_le bd hx)) _).trans hx.2
  have p : 0 < t := by
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos pos.le e, nn t]
  have k : t ≤ D/2 := csInf_le bd mem
  refine ⟨t,M,⟨p, by linarith⟩,pos,?_⟩
  intro d hd dt
  by_contra! high
  have bad : t-d ∈ B := ⟨by linarith, by rw [mul_sub]; linarith⟩
  have : t ≤ t-d := csInf_le bd bad
  linarith
/-- An accumulation of points at exactly the same radius forces arbitrarily large
increment per unit width of a thin annulus. The exception near x is kept for induction. -/
theorem crowded (tr : Travel X) {V : Set X → ℝ} (cost : Cost V) (a x : X)
    {t : ℝ} (ht : 0 < t) (tb : t ≤ 1/2)
    (near : ∀ ρ : ℝ, 0 < ρ → ∃ y, dist y a = t ∧ dist y x < ρ ∧ y ≠ x)
    (n : ℕ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ t ∧ ∀ d : ℝ, 0 < d → d < u → ∃ S : Set X, S ⊆ ball a t ∧
      (∀ z ∈ S, u ≤ dist z x ∨ dist z a ≤ t-d) ∧
      V (ball a (t-d)) + n*(d/4) ≤ V S := by
  induction n with
  | zero =>
    refine ⟨t, ht, le_rfl, fun d hd _ => ⟨ball a (t-d), ?_, ?_, by simp⟩⟩
    · exact ball_subset_ball (by linarith)
    · exact fun z hz => Or.inr (mem_ball.mp hz).le
  | succ n ih =>
    obtain ⟨u, hu, ut, pack⟩ := ih
    obtain ⟨y, ya, close, ne⟩ := near (u/3) (by linarith)
    obtain ⟨g, hg⟩ := tr y a
    let r := dist y x / 3
    have r0 : 0 < r := div_pos (dist_pos.mpr ne) (by norm_num)
    have ur : 3*r = dist y x := by unfold r; ring
    have ru : r < u := by linarith
    refine ⟨r, r0, ru.le.trans ut, ?_⟩
    intro d hd dr
    obtain ⟨S, inner, away, lo⟩ := pack d hd (dr.trans ru)
    have hmem : d/2 ∈ Icc 0 (dist y a) := by constructor <;> linarith
    let w := g (d/2)
    have wy : dist w y = d/2 := hg.left hmem
    have wa : dist w a = t-d/2 := (hg.right hmem).trans (by rw [ya])
    have prop (z : X) (hz : z ∈ closedBall w (d/4)) :
        r ≤ dist z x ∧ dist z x < u ∧ t-d < dist z a ∧ dist z a < t := by
      have zw := mem_closedBall.mp hz
      have zy := dist_triangle z w y
      have yx := dist_triangle y z x
      rw [dist_comm y z] at yx
      have zx := dist_triangle z y x
      have za := dist_triangle z w a
      have aw := dist_triangle w z a
      rw [dist_comm w z] at aw
      constructor
      · linarith
      exact ⟨by linarith, by linarith, by linarith⟩
    have dis : Disjoint S (closedBall w (d/4)) := by
      apply Set.disjoint_left.mpr
      intro z hz hm
      obtain ⟨_, p, q, _⟩ := prop z hm
      rcases away z hz with e|e <;> linarith
    refine ⟨S ∪ closedBall w (d/4), ?_, ?_, ?_⟩
    · exact union_subset inner (fun z hz => mem_ball.mpr (prop z hz).2.2.2)
    · intro z hz
      rcases hz with l|l
      · exact (away z l).imp_left (fun p => ru.le.trans p)
      exact Or.inl (prop z l).1
    have step := cost.charge S w (d/4) (by linarith) (by linarith) dis
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

/-- The cost bound forces a local bottleneck. No mobility or compactness is used here. -/
theorem local_gate (a b : X) (ne : a ≠ b) (tr : Travel X) (h : Budget X) : Gate X := by
  obtain ⟨V,cost⟩ := h
  obtain ⟨f,hf⟩ := tr a b
  have mono : Monotone (fun t => V (ball a t)) :=
    fun _ _ h => cost.mono (ball_subset_ball h)
  obtain ⟨t, M, ht0, _, slow⟩ := slow_shell (fun t => V (ball a t)) mono
    (fun _ => cost.base.trans (cost.mono (empty_subset _))) (lt_min (dist_pos.mpr ne) (show (0:ℝ) < 1/2 by norm_num))
  have ht : t ∈ Ioo 0 (dist a b) := ⟨ht0.1,(lt_min_iff.mp ht0.2).1⟩
  by_contra no
  have near (ρ : ℝ) (hp : 0 < ρ) :
      ∃ y, dist y a = t ∧ dist y (f t) < ρ ∧ y ≠ f t := by
    by_contra! none
    exact no (isolated_gate hf ht hp none)
  obtain ⟨n, hn⟩ := exists_nat_gt (4*M)
  obtain ⟨u, hu, ut, pack⟩ := crowded tr cost a (f t) ht.1 (lt_min_iff.mp ht0.2).2.le near n
  obtain ⟨d, hd, du⟩ := exists_between hu
  obtain ⟨S, sub, _, high⟩ := pack d hd du
  have lo := slow d hd (du.trans_le ut)
  have extra := mul_lt_mul_of_pos_right hn hd
  linarith [cost.mono sub]

theorem budget_gate (sc : Span X) (tr : Travel X) (h : Budget X) : Gate X := by
  obtain ⟨_,a,b,D⟩ := sc
  exact local_gate a b (dist_pos.mp (by linarith)) tr h

#print axioms isolated_gate
#print axioms slow_shell
#print axioms crowded
#print axioms local_gate
#print axioms budget_gate
end Motion
