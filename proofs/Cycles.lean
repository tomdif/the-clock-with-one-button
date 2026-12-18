import Fit
import OpenGap

/-! Experimental form using one repeated move for each finite request.
No condition about opposite points is needed if repetitions stay uniform. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X}

def Runs (a b : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ S : Finset X, ∃ (u : Shift X) (m : ℕ), 0 < m ∧
    dist a (u.val a) ≤ ε ∧ (m:ℝ)*dist a (u.val a) ≤ dist a b + ε ∧
    u.val^[2*m] a = a ∧ ∀ x ∈ S, ∃ i ≤ 2*m, dist (u.val^[i] a) x ≤ ε

lemma repeat_nat (r : Repeatable X) (u : Shift X) (n : ℕ) :
    ∃ v : Shift X, ∀ x, v.val x = u.val^[n] x := by
  obtain ⟨q,one,z,law⟩ := r u
  refine ⟨q n,?_⟩
  induction n with
  | zero => simpa using z
  | succ n ih =>
    intro x
    rw [Nat.cast_succ,add_comm,law,one,ih,Function.iterate_succ_apply']

theorem runs_trials (r : Repeatable X) (h : Runs a b) : Trials a b := by
  classical
  intro ε pe S
  obtain ⟨u,m,pm,small,cost,ret,cover⟩ := h ε pe (insert b S)
  obtain ⟨v,hv⟩ := repeat_nat r u m
  let p := fun i : ℕ => u.val^[i] a
  have back (i : ℕ) : p (i+2*m) = p i := by
    unfold p
    rw [Function.iterate_add_apply,ret]
  have edge (i : ℕ) : dist (p i) (p (i+1)) ≤ dist a (u.val a) := by
    unfold p
    rw [Function.iterate_succ_apply',dist_comm,u.property.2 _ a,dist_comm a]
  have opp (i : ℕ) : dist (p i) (p (i+m)) = dist (p 0) (p m) := by
    unfold p
    rw [add_comm i m,Function.iterate_add_apply,← hv,Function.iterate_zero_apply,
        ← hv,dist_comm,v.property.2 _ a,dist_comm a]
  exact ⟨⟨m,pm,p,rfl,back,_,small,edge,cost,opp,cover b (Finset.mem_insert_self _ _)⟩,
    fun x hx => cover _ (Finset.mem_insert_of_mem hx)⟩

lemma grid_cover {m : ℕ} (pm : 0 < m) (z : S1) :
    ∃ i ≤ 2*m, dist (mark m i) z ≤ 1/(2*(m:ℝ)) := by
  have mp : (0:ℝ) < m := by exact_mod_cast pm
  obtain ⟨t,ht,eq,_⟩ := coordinate 0 z
  rw [sub_zero] at eq
  let i := ⌊t*(2*m:ℝ)⌋₊
  have l : (i:ℝ) ≤ t*(2*m:ℝ) := Nat.floor_le (mul_nonneg ht.1 (by positivity))
  have r : t*(2*m:ℝ) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have top : (i:ℝ) ≤ 2*m := l.trans (mul_le_of_le_one_left (by positivity) ht.2)
  have le : (i:ℝ)/(2*m) ≤ t := (div_le_iff₀ (by positivity)).mpr l
  refine ⟨i,by exact_mod_cast top,?_⟩
  rw [← eq,mark,arc_gap (show (i:ℝ)/(2*m) ∈ Icc (0:ℝ) 1 from ⟨by positivity,le.trans ht.2⟩) ht]
  apply (min_le_left _ _).trans
  rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub,sub_le_iff_le_add,← add_div,
    le_div_iff₀ (by positivity)]
  linarith

#print axioms runs_trials
end Motion
