import Many

/-! Binary addition is recovered from simultaneous doubling and a neutral
point. No associativity, commutativity, or cancellation is assumed. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {η : ℝ}

theorem addition_stability {B : S1 → S1 → S1}
    (c : Continuous (fun p : S1 × S1 => B p.1 p.2)) (s : η < 1/2)
    (l : ∀ x, dist (B x 0) x ≤ η) (r : ∀ y, dist (B 0 y) y ≤ η)
    (d : ∀ x y, dist (B (x+x) (y+y)) (B x y + B x y) ≤ η) (x y) :
    dist (B x y) (x+y) ≤ η := by
  let F := fun a : Bool → S1 => B (a true) (a false)
  have hc : Continuous (fun a : Bool → S1 => (a true,a false)) :=
    (continuous_apply true).prodMk (continuous_apply false)
  have h : Continuous F := c.comp hc
  obtain ⟨n,k,_⟩ := many_clocks h s (fun a => d (a true) (a false))
  have left : n true = 1 := by
    have u : Continuous (fun t => B t 0) := c.comp (continuous_id.prodMk continuous_const)
    apply unique_winding u s
    · intro t
      simpa [F,blend_axis,Pi.single_apply] using k (Pi.single true t)
    intro t
    simpa only [one_zsmul] using l t
  have right : n false = 1 := by
    have u : Continuous (fun t => B 0 t) := c.comp (continuous_const.prodMk continuous_id)
    apply unique_winding u s
    · intro t
      simpa [F,blend_axis,Pi.single_apply] using k (Pi.single false t)
    intro t
    simpa only [one_zsmul] using r t
  let z := fun a : Bool => if a then x else y
  have eq : blend n z = x+y := by
    change n.sum (fun i m => m • z i) = _
    rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_bool,left,right]
    simp [z]
  have w := k z
  rw [eq] at w
  exact w

theorem addition_forced {B : S1 → S1 → S1}
    (c : Continuous (fun p : S1 × S1 => B p.1 p.2))
    (l : ∀ x, B x 0 = x) (r : ∀ y, B 0 y = y)
    (d : ∀ x y, B (x+x) (y+y) = B x y + B x y) :
    ∀ x y, B x y = x+y := by
  intro x y
  exact dist_eq_zero.mp (le_antisymm (addition_stability c (by norm_num : (0:ℝ) < 1/2)
    (fun a => by rw [l,dist_self]) (fun a => by rw [r,dist_self])
    (fun a b => by rw [d,dist_self]) x y) dist_nonneg)

theorem one_operation (F : S1 → S1) :
    (Continuous F ∧ ∀ x, F (x+x) = F x + F x) ↔
    ∀ (g : S1 →+ S1) (x : S1), F (g x) = g (F x) := by
  rw [center_circle]
  constructor
  · rintro ⟨c,h⟩
    exact (double_exact c).mp h
  rintro ⟨n,h,_⟩
  have e : F = (endOfInt n : S1 → S1) := funext h
  exact ⟨e.symm ▸ (endOfInt n).continuous,fun x => by rw [h,h,smul_add]⟩

#print axioms addition_stability
#print axioms addition_forced
#print axioms one_operation
end Motion
