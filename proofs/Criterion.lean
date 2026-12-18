import Cycles
import NoGap

/-! Converse. A metric circle passes every finite experiment with exact
returns, and the total cost of a lap is twice the landmark distance. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

lemma Similar.reverse_dist (e : Similar X S1) (x y : X) :
    dist x y = e.unit * dist (e.toHomeomorph x) (e.toHomeomorph y) := by
  rw [e.factor,mul_div_cancel₀ _ e.pos.ne']

theorem circle_runs (e : Similar X S1) : ∃ a b : X, a ≠ b ∧ Runs a b := by
  obtain ⟨a,ha⟩ := e.toHomeomorph.surjective 0
  obtain ⟨b,hb⟩ := e.toHomeomorph.surjective (circleMk (1/2))
  have pos := e.pos
  have diam : dist a b = e.unit/2 := by
    rw [e.reverse_dist,ha,hb,dist_comm (0:S1),dist_zero_right,circleMk_norm_eq_abs (by norm_num)]
    norm_num
    ring
  refine ⟨a,b,dist_pos.mp (by linarith),?_⟩
  intro ε pe S
  obtain ⟨m,l⟩ := exists_nat_gt (e.unit/(2*ε))
  have mp : (0:ℝ) < m := lt_trans (by positivity) l
  have pm : 0 < m := by exact_mod_cast mp
  let α := circleMk (1/(2*m:ℝ))
  let u := e.back (turn (IsometryEquiv.refl S1) α)
  have succ (x : X) : e.toHomeomorph (u.val x) = α + e.toHomeomorph x := by
    change e.toHomeomorph (e.toHomeomorph.symm (α + e.toHomeomorph x)) = _
    rw [e.toHomeomorph.apply_symm_apply]
  have hit (i : ℕ) : e.toHomeomorph (u.val^[i] a) = mark m i := by
    induction i with
    | zero => simp [mark,ha]
    | succ i ih =>
      rw [Function.iterate_succ_apply',succ,ih,mark,mark,Nat.cast_succ,add_div,map_add,add_comm]
  have cost : dist a (u.val a) = e.unit*(1/(2*m:ℝ)) := by
    rw [e.reverse_dist,← Function.iterate_zero_apply u.val a]
    change e.unit * dist (e.toHomeomorph (u.val^[0] a)) (e.toHomeomorph (u.val^[1] a)) = _
    rw [hit,hit,mark_gap pm (by omega) (by omega)]
    norm_num
  have small : e.unit*(1/(2*m:ℝ)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2*ε)).mp l]
  refine ⟨u,m,pm,cost.trans_le small,?_,?_,?_⟩
  · rw [cost,diam]
    have eq : (m:ℝ)*(e.unit*(1/(2*m:ℝ))) = e.unit/2 := by field_simp
    linarith
  · apply e.toHomeomorph.injective
    rw [hit,ha,show mark m (2*m) = mark m 0 by simpa using mark_wrap pm 0]
    simp [mark]
  intro x _
  obtain ⟨i,hi,grid⟩ := grid_cover pm (e.toHomeomorph x)
  exact ⟨i,hi,by rw [e.reverse_dist,hit]; exact (mul_le_mul_of_nonneg_left grid pos.le).trans small⟩

theorem trials_iff_circle [CompleteSpace X] :
    (∃ a b : X, a ≠ b ∧ Trials a b) ↔ Nonempty (Similar X S1) := by
  constructor
  · rintro ⟨a,b,ne,h⟩
    obtain ⟨⟨e,_⟩,_⟩ := finite_trials h ne
    exact ⟨e⟩
  rintro ⟨e⟩
  obtain ⟨n,hn,_⟩ := e.arithmetic circle_arithmetic
  obtain ⟨a,b,ne,r⟩ := circle_runs e
  exact ⟨a,b,ne,runs_trials (additive_repetition ⟨n,hn.1.1⟩) r⟩

theorem arithmetic_trials [CompleteSpace X] :
    (AdditiveReading X ∧ ∃ a b : X, a ≠ b ∧ Runs a b) ↔ Nonempty (Similar X S1) := by
  constructor
  · rintro ⟨add,a,b,ne,h⟩
    exact trials_iff_circle.mp ⟨a,b,ne,runs_trials (additive_repetition add) h⟩
  rintro ⟨e⟩
  obtain ⟨n,hn,_⟩ := e.arithmetic circle_arithmetic
  exact ⟨⟨n,hn.1.1⟩,circle_runs e⟩

#print axioms circle_runs
#print axioms trials_iff_circle
#print axioms arithmetic_trials
end Motion
