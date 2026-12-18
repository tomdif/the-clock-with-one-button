/-
Bridge from the film's checked many-clock theorem to charge flow.
This edition imports the film’s Many module directly.
-/
import Many

set_option autoImplicit false
noncomputable section
open Motion CircleIntegerGeometry

namespace UnifiedTheory.OrbitClock
variable {I V : Type} {F : (I → S1) → S1} {η : ℝ}

def pairing (n : I →₀ ℤ) (a : I → ℤ) : ℤ :=
  ∑ i ∈ n.support, n i * a i

theorem blend_line (n : I →₀ ℤ) (a : I → ℤ) (t : S1) :
    blend n (fun i => a i • t) = (pairing n a) • t := by
  simp only [blend,pairing,Finset.sum_smul,mul_smul]

/-- Independent tests on the gauge circles force exact integer divergence.
The input set may be infinite. -/
theorem transport (c : Continuous F) (s : η < 1/2)
    (h : ∀ x, dist (F (x+x)) (F x + F x) ≤ η)
    (B : V → I → ℤ) (q : V → ℤ)
    (g : ∀ v t, dist (F (fun i => B v i • t)) (q v • t) ≤ η) :
    ∃! n : I →₀ ℤ, TracksMany F η n ∧ ∀ v, pairing n (B v) = q v := by
  obtain ⟨n,hn,hu⟩ := many_clocks c s h
  refine ⟨n,⟨hn,?_⟩,fun m hm => hu m hm.1⟩
  intro v
  have ct : Continuous (fun t : S1 => F (fun i => B v i • t)) := by
    apply c.comp
    exact continuous_pi (fun i => (endOfInt (B v i)).continuous)
  apply unique_winding ct s
  · intro t
    simpa only [blend_line] using hn (fun i => B v i • t)
  · exact g v

theorem neutral [Fintype V] (n : I →₀ ℤ) (B : V → I → ℤ)
    (h : ∀ i, ∑ v, B v i = 0) :
    ∑ v, pairing n (B v) = 0 := by
  unfold pairing
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,h]
  simp

/-- In the many-clock predictor a remote coordinate tested against
zero on its entire circle with error below half a turn must drop out. -/
theorem missing_input [DecidableEq I] (c : Continuous F) (s : η < 1/2)
    {n : I →₀ ℤ} (h : TracksMany F η n) (i : I)
    (g : ∀ t, dist (F (Pi.single i t)) 0 ≤ η) : n i = 0 := by
  have ct : Continuous (fun t : S1 => F (Pi.single i t)) := by
    apply c.comp
    apply continuous_pi
    intro j
    by_cases p : j=i
    · subst j; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne p]; exact continuous_const
  apply unique_winding ct s
  · intro t
    simpa only [blend_axis] using h (Pi.single i t)
  · intro t
    simpa using g t

/-- For k interchangeable path phases the common charge is a multiple
of k. Agreement only on single-input tests suffices for interchange. -/
theorem equal_paths [Fintype I] [Nonempty I] [DecidableEq I]
    (c : Continuous F) (s : η < 1/2)
    (h : ∀ x, dist (F (x+x)) (F x + F x) ≤ η)
    (q : ℤ) (g : ∀ t, dist (F (fun _ => t)) (q • t) ≤ η)
    (p : ∀ i j t, F (Pi.single i t) = F (Pi.single j t)) :
    (Fintype.card I : ℤ) ∣ q := by
  obtain ⟨n,⟨hn,hd⟩,_⟩ :=
    transport c s h (fun (_ : Unit) (_ : I) => (1 : ℤ)) (fun _ => q)
      (fun _ t => by simpa using g t)
  obtain ⟨j⟩ := ‹Nonempty I›
  have he (i : I) : n i = n j := by
    have ct : Continuous (fun t : S1 => F (Pi.single i t)) := by
      apply c.comp
      apply continuous_pi
      intro k
      by_cases a : k=i
      · subst k; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne a]; exact continuous_const
    apply unique_winding ct s
    · intro t
      simpa only [blend_axis] using hn (Pi.single i t)
    · intro t
      change dist (F (Pi.single i t)) _ ≤ η
      rw [p i j]
      simpa only [blend_axis] using hn (Pi.single j t)
  refine ⟨n j,?_⟩
  calc
    q = pairing n (fun _ => 1) := (hd ()).symm
    _ = ∑ i, n i := by
      change n.sum (fun _ m => m * (1:ℤ)) = _
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp
    _ = (Fintype.card I : ℤ)*n j := by simp [he]

/-- On any finite vertex cut, nonzero total charge requires
a supporting edge that actually crosses the cut. -/
theorem cut_witness (n : I →₀ ℤ) (B : V → I → ℤ)
    (q : V → ℤ) (h : ∀ v, pairing n (B v) = q v)
    (A : Finset V) (hq : ∑ v ∈ A, q v ≠ 0) :
    ∃ i ∈ n.support, (∑ v ∈ A, B v i) ≠ 0 := by
  by_contra! no
  apply hq
  simp_rw [← h,pairing]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum,no i hi,mul_zero]

theorem charge_one_forbids_symmetric_pair (P : (Bool → S1) → S1)
    (c : Continuous P) (s : η < 1/2)
    (h : ∀ x, dist (P (x+x)) (P x + P x) ≤ η)
    (g : ∀ t, dist (P (fun _ => t)) t ≤ η)
    (p : ∀ i j t, P (Pi.single i t) = P (Pi.single j t)) : False := by
  have hq := equal_paths c s h 1 (fun t => by simpa using g t) p
  norm_num at hq


/-- A continuously deformed phase has the initial winding if its
endpoint is uniformly within less than a half turn of an integer map.
No doubling test at intermediate times is needed. -/
theorem winding_along_time (P : ℝ → S1 → S1)
    (c : Continuous (fun p : ℝ × S1 => P p.1 p.2))
    (t : ℝ) (m n : ℤ) (h0 : ∀ z, P 0 z = m • z)
    (s : η < 1/2) (hn : Tracks (P t) η n) : m=n := by
  have cm : Continuous circleMk := AddCircle.continuous_mk' (1:ℝ)
  let f : C(ℝ × ℝ,S1) := ⟨fun p => P p.1 (circleMk p.2),
    c.comp (continuous_fst.prodMk (cm.comp continuous_snd))⟩
  obtain ⟨r,hr,he⟩ := lift_small (f (t,0))
  have cover : IsCoveringMap circleMk := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨L,⟨start,eq⟩,_⟩ := cover.existsUnique_continuousMap_lifts f (t,0) r he
  have le (u x : ℝ) : circleMk (L (u,x)) = P u (circleMk x) := congrFun eq (u,x)
  have fixed (u : ℝ) : Continuous (fun x => L (u,x)) :=
    L.continuous.comp (continuous_const.prodMk continuous_id)
  have vert (x : ℝ) : Continuous (fun u => L (u,x)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have a : L (0,1)-L (0,0)-(m:ℝ)=0 := by
    have hh := same_lift (F:=fun x => L (0,x)-L (0,0)-(m:ℝ)*x)
      (((fixed 0).sub continuous_const).sub (continuous_const.mul continuous_id))
      (by simp) (by
        intro x
        rw [map_sub,map_sub,le,le,h0,h0,map_zero,smul_zero,sub_zero,
          ← zsmul_eq_mul,map_zsmul,sub_self]) 1
    simpa using hh
  have b : L (t,1)-L (t,0)-(m:ℝ)=0 := by
    apply same_lift (F:=fun u => L (u,1)-L (u,0)-(m:ℝ))
      (((vert 1).sub (vert 0)).sub continuous_const) a
    intro u
    rw [map_sub,map_sub,le,le,circleMk_one,map_zero,circleMk_intCast,sub_self,sub_self]
  have hstart : |L (t,0)| ≤ 1/2 := by rw [start]; exact hr
  have near := lift_near (fixed t) hstart (le t) s hn
  obtain ⟨h1,h2⟩ := abs_le.mp (near 1)
  obtain ⟨h3,h4⟩ := abs_le.mp (near 0)
  have realBound : (-1:ℝ) < (m:ℝ)-n ∧ (m:ℝ)-n < 1 := by constructor <;> linarith
  have intBound : (-1:ℤ) < m-n ∧ m-n < 1 := by exact_mod_cast realBound
  omega

/-- Global compact phase dynamics starting at a coordinate. Passing the
film test at one time forces the original coordinate at that time up to
the tested accuracy, even for infinitely many input clocks. -/
theorem phase_time (U : ℝ → (I → S1) → S1) (j : I)
    (c : Continuous (fun p : ℝ × (I → S1) => U p.1 p.2))
    (h0 : ∀ x, U 0 x = x j) (t : ℝ) (s : η < 1/2)
    (h : ∀ x, dist (U t (x+x)) (U t x + U t x) ≤ η) :
    ∀ x, dist (U t x) (x j) ≤ η := by
  classical
  have ct : Continuous (U t) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨n,hn,_⟩ := many_clocks ct s h
  have key (i : I) : (if i=j then (1:ℤ) else 0) = n i := by
    let P := fun (u : ℝ) (z : S1) => U u (Pi.single i z)
    have ax : Continuous (fun z : S1 => Pi.single (M := fun _ : I => S1) i z) := by
      apply continuous_pi
      intro k
      by_cases p : k=i
      · subst k; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne p]; exact continuous_const
    have cp : Continuous (fun p : ℝ × S1 => P p.1 p.2) :=
      c.comp (continuous_fst.prodMk (ax.comp continuous_snd))
    apply winding_along_time P cp t _ _ _ s
    · intro z
      simpa only [P,blend_axis] using hn (Pi.single i z)
    · intro z
      unfold P
      rw [h0]
      by_cases he : i=j
      · subst i; simp
      · simp [he]
  have hj : n j = 1 := by simpa using (key j).symm
  intro x
  have eq : blend n x = x j := by
    unfold blend
    rw [Finset.sum_eq_single j,hj,one_zsmul]
    · intro i _ hne
      rw [← key i,ite_eq_right hne,zero_zsmul]
    · intro hnot
      exact False.elim (hnot (Finsupp.mem_support_iff.mpr (by simp [hj])))
  rw [← eq]
  exact hn x

theorem phase_time_exact (U : ℝ → (I → S1) → S1) (j : I)
    (c : Continuous (fun p : ℝ × (I → S1) => U p.1 p.2))
    (h0 : ∀ x, U 0 x = x j) (t : ℝ)
    (h : ∀ x, U t (x+x) = U t x + U t x) : ∀ x, U t x = x j := by
  intro x
  have a := phase_time U j c h0 t (η:=0) (by norm_num)
    (fun y => by rw [h,dist_self]) x
  exact dist_eq_zero.mp (le_antisymm a dist_nonneg)

/-- Continuous lifting step for the collar experiment.
The handle theorem and smooth flow argument are external. -/
theorem global_unwrap {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X,S1)) (x : X) :
    ∃ L : C(X,ℝ), |L x| ≤ 1/2 ∧ ∀ y, circleMk (L y) = f y := by
  obtain ⟨r,hr,he⟩ := lift_small (f x)
  have cov : IsCoveringMap circleMk := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨L,⟨a,b⟩,_⟩ := cov.existsUnique_continuousMap_lifts f x r he
  exact ⟨L,by rw [a]; exact hr,fun y => congrFun b y⟩

/-- If a forward segment and a bounded return path have the stated
integral estimates, then the closed curve has mean at least m-eps. -/
theorem circulation {m M D T eps arc back len : ℝ}
    (margin : 0 ≤ m-eps) (lead : (M+m-eps)*D ≤ eps*T)
    (run : m*T ≤ arc) (ret : -M*D ≤ back) (size : len ≤ D) :
    (m-eps)*(T+len) ≤ arc+back := by
  linarith only [lead,run,ret,mul_le_mul_of_nonneg_left size margin]

/-- A continuous sweep of the unwrapped circulation from zero to at
least half a turn includes an antipodal reading. -/
theorem half_turn_sweep (s : ℝ → ℝ) (hs : ContinuousOn s (Set.Icc 0 1))
    (hz : s 0 = 0) (hh : 1/2 ≤ s 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, circleMk (s u) = circleMk (1/2) := by
  obtain ⟨u,h,e⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hs
    (show (1:ℝ)/2 ∈ Set.Icc (s 0) (s 1) from ⟨by rw [hz]; norm_num,hh⟩)
  exact ⟨u,h,congrArg circleMk e⟩

end UnifiedTheory.OrbitClock

#print axioms UnifiedTheory.OrbitClock.blend_line
#print axioms UnifiedTheory.OrbitClock.transport
#print axioms UnifiedTheory.OrbitClock.neutral
#print axioms UnifiedTheory.OrbitClock.missing_input
#print axioms UnifiedTheory.OrbitClock.equal_paths
#print axioms UnifiedTheory.OrbitClock.cut_witness
#print axioms UnifiedTheory.OrbitClock.charge_one_forbids_symmetric_pair
#print axioms UnifiedTheory.OrbitClock.winding_along_time
#print axioms UnifiedTheory.OrbitClock.phase_time
#print axioms UnifiedTheory.OrbitClock.phase_time_exact
#print axioms UnifiedTheory.OrbitClock.global_unwrap
#print axioms UnifiedTheory.OrbitClock.circulation
#print axioms UnifiedTheory.OrbitClock.half_turn_sweep
