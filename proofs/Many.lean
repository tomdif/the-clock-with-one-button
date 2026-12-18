import Box

/-! One unary dynamic controls continuous operations with even infinitely
many inputs. Their integer coefficients have finite support. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {ι : Type}

def blend (n : ι →₀ ℤ) (x : ι → S1) : S1 := ∑ i ∈ n.support, n i • x i

def weighted (n : ι →₀ ℤ) (t : ι → ℝ) : ℝ := ∑ i ∈ n.support, (n i:ℝ)*t i

lemma blend_axis [DecidableEq ι] (n : ι →₀ ℤ) (i : ι) (x : S1) :
    blend n (Pi.single i x) = n i • x := by
  unfold blend
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,smul_zero]
  intro h
  have z : n i = 0 := by simpa only [Finsupp.mem_support_iff,not_not] using h
  simp [z]

lemma weighted_axis [DecidableEq ι] (n : ι →₀ ℤ) (i : ι) (t : ι → ℝ) :
    weighted n (t + boxAxis i) = weighted n t + n i := by
  simp only [weighted,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [boxAxis_apply]
  · intro j _ h
    simp [boxAxis_apply,h]
  intro h
  have z : n i = 0 := by simpa only [Finsupp.mem_support_iff,not_not] using h
  simp [z]

lemma weighted_double (n : ι →₀ ℤ) (t : ι → ℝ) :
    weighted n (t+t) = weighted n t + weighted n t := by
  simp only [weighted,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma blend_wrap (n : ι →₀ ℤ) (t : ι → ℝ) :
    blend n (wrap t) = circleMk (weighted n t) := by
  simp only [blend,weighted,map_sum,wrap,← zsmul_eq_mul,map_zsmul]

variable {f : (ι → S1) → S1} {η : ℝ}

def TracksMany (f : (ι → S1) → S1) (η : ℝ) (n : ι →₀ ℤ) : Prop :=
  ∀ x, dist (f x) (blend n x) ≤ η

theorem unique_many (c : Continuous f) (s : η < 1/2) {m n : ι →₀ ℤ}
    (u : TracksMany f η m) (v : TracksMany f η n) : m = n := by
  classical
  ext i
  have ct : Continuous (fun x : S1 => Pi.single (M:=fun _ : ι => S1) i x) := by
    apply continuous_pi
    intro j
    by_cases p : j = i
    · subst j;simp only [Pi.single_eq_same]; exact continuous_id
    simp only [Pi.single_eq_of_ne p]
    exact continuous_const
  apply unique_winding (c.comp ct) s
  · intro x
    simpa only [blend_axis,Function.comp_apply] using u (Pi.single i x)
  intro x
  simpa only [blend_axis,Function.comp_apply] using v (Pi.single i x)

theorem many_clocks (c : Continuous f) (s : η < 1/2)
    (h : ∀ x, dist (f (x+x)) (f x + f x) ≤ η) :
    ∃! n : ι →₀ ℤ, TracksMany f η n := by
  classical
  obtain ⟨L,cont,start,eq⟩ := box_lift c
  choose n step using lift_periods cont eq
  have fin := finite_winding cont n step
  let m := Finsupp.onFinset fin.toFinset n (fun i hi => fin.mem_toFinset.mpr hi)
  let b := fun t => L t - weighted m t
  have cb : Continuous b := cont.sub
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i)))
  have per (i : ι) : Function.Periodic b (boxAxis i) := by
    intro t
    unfold b
    rw [step,weighted_axis,show m i = n i from rfl]
    ring
  have bound : ∀ t, |L (t+t)-(L t+L t)| ≤ η := by
    refine no_wrap (u:=fun t => L (t+t)-(L t+L t))
      ((cont.comp (continuous_id.add continuous_id)).sub (cont.add cont))
      (by simpa using start) s ?_
    intro t
    have plus : wrap (t+t) = wrap t + wrap t := by funext j;simp [wrap]
    rw [map_sub,map_add,eq,eq,plus,← dist_eq_norm]
    exact h _
  have near (t : ι → ℝ) : |b (t+t) - (b t+b t)| ≤ η := by
    rw [show b (t+t) - (b t+b t) = L (t+t)-(L t+L t) by
      unfold b; rw [weighted_double];ring]
    exact bound t
  have stay : TracksMany f η m := by
    intro x
    choose t _ e using fun i => lift_small (x i)
    have rep : wrap t = x := funext e
    rw [← rep,blend_wrap,dist_eq_norm,← eq,← map_sub]
    exact (circleMk_norm_le_abs _).trans (box_stability cb per near t)
  exact ⟨m,stay,fun _ k => unique_many c s k stay⟩

theorem exact_clocks (c : Continuous f) :
    (∀ x, f (x+x) = f x + f x) ↔ ∃! n : ι →₀ ℤ, ∀ x, f x = blend n x := by
  constructor
  · intro h
    have l : ∀ x, dist (f (x+x)) (f x + f x) ≤ 0 := fun x => by rw [h,dist_self]
    simpa [TracksMany] using (many_clocks c (by norm_num) l)
  rintro ⟨n,h,_⟩ x
  rw [h,h]
  simp only [blend,Pi.add_apply,smul_add,Finset.sum_add_distrib]

#print axioms unique_many
#print axioms many_clocks
#print axioms exact_clocks
end Motion
