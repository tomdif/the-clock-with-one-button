import Calibration

/-! Bounds for real lifts in an arbitrary product of lines. -/
noncomputable section
open Set Metric CircleIntegerGeometry Filter Topology
namespace Motion

variable {ι : Type}

lemma no_wrap {u : (ι → ℝ) → ℝ} {η : ℝ} (cont : Continuous u) (start : |u 0| ≤ 1/2)
    (small : η < 1/2) (close : ∀ t, ‖circleMk (u t)‖ ≤ η) (t : ι → ℝ) : |u t| ≤ η := by
  let r := fun s : ℝ => s • t
  have hr : Continuous r := continuous_id.smul continuous_const
  simpa [r] using confined (cont.comp hr) (by simpa [r] using start) small
    (fun s => close (r s)) 1

def wrap (u : ι → ℝ) : ι → S1 := fun i => circleMk (u i)

lemma box_lift {f : (ι → S1) → S1} (h : Continuous f) :
    ∃ L : (ι → ℝ) → ℝ, Continuous L ∧ |L 0| ≤ 1/2 ∧
      ∀ t, circleMk (L t) = f (wrap t) := by
  have proj : Continuous (@wrap ι) := continuous_pi fun i =>
    (show Continuous circleMk from AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)
  let g : C(ι → ℝ,S1) := ⟨_,h.comp proj⟩
  obtain ⟨r,small,hr⟩ := lift_small (g 0)
  have cover : IsCoveringMap circleMk := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨L,⟨start,eq⟩,_⟩ := cover.existsUnique_continuousMap_lifts g 0 r hr
  exact ⟨L,L.continuous,by rw [start]; exact small,fun t => congrFun eq t⟩

variable [DecidableEq ι]

def boxAxis (i : ι) : ι → ℝ := Pi.single i 1

lemma boxAxis_apply (i j : ι) : boxAxis i j = if j = i then 1 else 0 := by
  simp [boxAxis,Pi.single_apply]

theorem lift_periods {f : (ι → S1) → S1} {L : (ι → ℝ) → ℝ} (c : Continuous L)
    (eq : ∀ t, circleMk (L t) = f (wrap t)) (i : ι) :
    ∃ k : ℤ, ∀ t, L (t+boxAxis i) = L t + k := by
  have p (t : ι → ℝ) : circleMk (L (t + boxAxis i)) = circleMk (L t) := by
    rw [eq,eq]
    congr 1
    funext j
    simp only [wrap,Pi.add_apply,boxAxis_apply,map_add]
    split <;> simp [circleMk_one]
  obtain ⟨n,en⟩ := (circleMk_eq_iff _ _).mp (p 0)
  refine ⟨n,fun t => ?_⟩
  let b := fun t => L (t+boxAxis i) - L t - (n:ℝ)
  have cb : Continuous b := ((c.comp (continuous_id.add continuous_const)).sub c).sub continuous_const
  have z : b 0 = 0 := sub_eq_zero.mpr en.symm
  have kills (u) : ‖circleMk (b u)‖ ≤ 0 := by
    unfold b
    rw [map_sub,map_sub,p,circleMk_intCast,sub_self,sub_self,norm_zero]
  have l := abs_nonpos_iff.mp (no_wrap cb (by rw [z,abs_zero]; norm_num)
    (by norm_num : (0:ℝ)<1/2) kills t)
  unfold b at l
  linarith

theorem box_stability {b : (ι → ℝ) → ℝ} {η : ℝ} (h : Continuous b)
    (per : ∀ i, Function.Periodic b (boxAxis i))
    (d : ∀ t, |b (t+t) - (b t+b t)| ≤ η) (t : ι → ℝ) : |b t| ≤ η := by
  have z : (0 : ι → ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨x,_,hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr z) h.abs.continuousOn
  have top (u : ι → ℝ) : |b u| ≤ |b x| := by
    let v := fun i => ⌊u i⌋ • boxAxis i
    have s (F : Finset ι) : Function.Periodic b (∑ i ∈ F, v i) := by
      induction F using Finset.induction_on with
      | empty => simp [Function.Periodic]
      | @insert a F ha ih =>
        rw [Finset.sum_insert ha]
        exact ((per a).zsmul _).add_period ih

    let w : ι → ℝ := fun j => ⌊u j⌋
    have lim : Tendsto (fun F : Finset ι => ∑ i ∈ F, v i) atTop (𝓝 w) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply Filter.EventuallyEq.tendsto
      filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with S hS
      have hj : j ∈ S := hS (Finset.mem_singleton_self j)
      simp [v,Finset.sum_apply,boxAxis_apply,zsmul_eq_mul,hj,w]
    have same : b (u-w) = b u := by
      apply tendsto_nhds_unique ((h.tendsto (u-w)).comp (tendsto_const_nhds.sub lim))
      apply Filter.EventuallyEq.tendsto
      exact Eventually.of_forall fun S => (s S).sub_eq u
    have k : u-w ∈ Icc (0:ι → ℝ) 1 := by
      constructor
      · exact fun j => sub_nonneg.mpr (Int.floor_le _)
      intro j
      change u j - (⌊u j⌋:ℝ) ≤ 1
      linarith [Int.lt_floor_add_one (u j)]
    have l : |b (u-w)| ≤ |b x| := hi k
    rwa [same] at l
  apply (top t).trans
  obtain ⟨l,r⟩ := abs_le.mp (d x)
  have s := top (x+x)
  rcases le_total 0 (b x) with p|p
  · rw [abs_of_nonneg p] at s ⊢
    linarith [le_abs_self (b (x+x))]
  rw [abs_of_nonpos p] at s ⊢
  linarith [neg_le_abs (b (x+x))]


/-- Whole turns in individual coordinates tend to the zero vector
in the product topology as the index leaves every finite set. -/
theorem finite_winding {L : (ι → ℝ) → ℝ} (c : Continuous L) (n : ι → ℤ)
    (periods : ∀ i t, L (t+boxAxis i) = L t + (n i:ℝ)) :
    {i | n i ≠ 0}.Finite := by
  have axes : Tendsto (boxAxis : ι → ι → ℝ) cofinite (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply Filter.EventuallyEq.tendsto
    have avoid : ∀ᶠ i in cofinite, j ≠ i := by
      rw [eventually_cofinite]
      simp
    filter_upwards [avoid] with i hi
    simp [boxAxis_apply,hi]
  have small := ((c.tendsto 0).comp axes).eventually (ball_mem_nhds (L 0) one_pos)
  apply (eventually_cofinite (p:=fun i => n i = 0)).mp
  filter_upwards [small] with i hi
  have w := periods i 0
  rw [zero_add] at w
  change L (boxAxis i) ∈ ball (L 0) 1 at hi
  rw [mem_ball,Real.dist_eq,w,add_sub_cancel_left,abs_lt] at hi
  have cast : (-1:ℤ) < n i ∧ n i < 1 := by exact_mod_cast hi
  omega

#print axioms lift_periods
#print axioms box_stability
#print axioms finite_winding
end Motion
