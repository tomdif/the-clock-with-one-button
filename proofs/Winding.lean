import Intersection
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

/-! A continuous map can be tested against a single doubling operation. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

/-- The real lift is normalized at zero. No assumption that f fixes zero. -/
theorem winding_lift {f : S1 → S1} (c : Continuous f) :
    ∃ (L : ℝ → ℝ) (n : ℤ), Continuous L ∧ |L 0| ≤ 1/2 ∧
      (∀ t, circleMk (L t) = f (circleMk t)) ∧ ∀ t, L (t+1) = L t + n := by
  have h : Continuous circleMk := AddCircle.continuous_mk' (1:ℝ)
  let g : C(ℝ,S1) := ⟨_,c.comp h⟩
  obtain ⟨r,small,hr⟩ := lift_small (g 0)
  have cover : IsCoveringMap circleMk := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨L,⟨start,eq⟩,_⟩ := cover.existsUnique_continuousMap_lifts g 0 r hr
  have e (t : ℝ) : circleMk (L t) = f (circleMk t) := congrFun eq t
  have p (t : ℝ) : circleMk (L (t+1)) = circleMk (L t) := by
    rw [e,e,map_add,circleMk_one,add_zero]
  obtain ⟨n,en⟩ := (circleMk_eq_iff _ _).mp (p 0)
  refine ⟨L,n,L.continuous,by rw [start];exact small,e,fun t => ?_⟩
  let b : ℝ → ℝ := fun u => L (u+1) - L u - (n:ℝ)
  have cb : Continuous b := ((L.continuous.comp
    (continuous_id.add continuous_const)).sub L.continuous).sub continuous_const
  have z : b 0 = 0 := sub_eq_zero.mpr en.symm
  have kills (u) : circleMk (b u) = 0 := by
    rw [show b u = L (u+1) - L u - n from rfl,map_sub,map_sub,p,circleMk_intCast,sub_self,sub_self]
  have l : L (t+1)-L t-(n:ℝ) = 0 := same_lift cb z kills t
  linarith

lemma confined {u : ℝ → ℝ} {η : ℝ} (cont : Continuous u) (start : |u 0| ≤ 1/2)
    (small : η < 1/2) (close : ∀ t, ‖circleMk (u t)‖ ≤ η) (t : ℝ) :
    |u t| ≤ η := by
  have b : |u t| ≤ 1/2 := by
    by_contra! large
    obtain ⟨x,e⟩ := intermediate_value_univ 0 t cont.abs
      (show (1:ℝ)/2 ∈ Icc |u 0| |u t| from ⟨start,large.le⟩)
    change |u x| = 1/2 at e
    have h := close x
    rw [circleMk_norm_eq_abs e.le,e] at h
    exact small.not_ge h
  exact (circleMk_norm_eq_abs b).symm.trans_le (close t)

/-- A continuous periodic function is controlled by its doubling defect. -/
theorem periodic_stability {b : ℝ → ℝ} {η : ℝ} (h : Continuous b)
    (per : Function.Periodic b 1) (d : ∀ t, |b (t+t) - (b t+b t)| ≤ η) (t : ℝ) :
    |b t| ≤ η := by
  obtain ⟨x,_,hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1))
    h.abs.continuousOn
  have top (u : ℝ) : |b u| ≤ |b x| := by
    have k : u - ⌊u⌋ • (1:ℝ) ∈ Icc (0:ℝ) 1 := by
      rw [zsmul_eq_mul,mul_one]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one u]⟩
    have w : |b (u-⌊u⌋ • (1:ℝ))| ≤ |b x| := hi k
    rwa [(per.zsmul ⌊u⌋).sub_eq] at w
  apply (top t).trans
  obtain ⟨l,r⟩ := abs_le.mp (d x)
  have s := top (x+x)
  rcases le_total 0 (b x) with p|p
  · rw [abs_of_nonneg p] at s ⊢
    linarith [le_abs_self (b (x+x))]
  rw [abs_of_nonpos p] at s ⊢
  linarith [neg_le_abs (b (x+x))]

#print axioms winding_lift
#print axioms periodic_stability
end Motion
