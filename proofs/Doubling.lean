import Winding

/-! The stable integer test needs no initial linearity, choice of winding
number, invertibility, or value at the origin. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

def DoubleError (f : S1 → S1) (η : ℝ) : Prop :=
  ∀ x, dist (f (x+x)) (f x + f x) ≤ η

def Tracks (f : S1 → S1) (η : ℝ) (m : ℤ) : Prop :=
  ∀ x, dist (f x) (m • x) ≤ η

variable {f : S1 → S1} {η : ℝ}

lemma lift_near {L : ℝ → ℝ} (cont : Continuous L) (start : |L 0| ≤ 1/2)
    (eq : ∀ t, circleMk (L t) = f (circleMk t)) (s : η < 1/2) {m : ℤ} (h : Tracks f η m) :
    ∀ u : ℝ, |L u - (m:ℝ)*u| ≤ η := by
  refine confined (u:=fun t => L t - (m:ℝ)*t)
    (cont.sub (continuous_const.mul continuous_id)) (by simpa using start) s ?_
  intro t
  have l := h (circleMk t)
  rw [dist_eq_norm,← eq,← map_zsmul,← map_sub,zsmul_eq_mul] at l
  exact l

theorem unique_winding (c : Continuous f) (s : η < 1/2) {m n : ℤ}
    (h : Tracks f η m) (k : Tracks f η n) : m = n := by
  obtain ⟨L,_,cont,start,eq,_⟩ := winding_lift c
  obtain ⟨u,v⟩ := abs_le.mp (lift_near cont start eq s h 1)
  obtain ⟨x,y⟩ := abs_le.mp (lift_near cont start eq s k 1)
  have l : (-1:ℝ) < (m:ℝ)-n ∧ (m:ℝ)-n < 1 := by constructor <;> linarith
  have j : (-1:ℤ) < m-n ∧ m-n < 1 := by exact_mod_cast l
  omega

/-- Every continuous nearly doubling-compatible map is uniformly near
one and only one integer multiplication, with no loss in the tolerance. -/
theorem doubling_test (c : Continuous f) (s : η < 1/2) (h : DoubleError f η) :
    ∃! m : ℤ, Tracks f η m := by
  obtain ⟨L,n,cont,start,eq,per⟩ := winding_lift c
  let b : ℝ → ℝ := fun t => L t - (n:ℝ)*t
  have cb : Continuous b := cont.sub (continuous_const.mul continuous_id)
  have period : Function.Periodic b 1 := by
    intro t
    unfold b
    rw [per]
    ring
  have defectBound : ∀ t, |L (t+t) - (L t+L t)| ≤ η := by
    refine confined (u:=fun t => L (t+t)-(L t+L t))
      ((cont.comp (continuous_id.add continuous_id)).sub (cont.add cont))
      (by simpa using start) s ?_
    intro t
    rw [map_sub,map_add,eq,eq,map_add,← dist_eq_norm]
    exact h _
  have near (t : ℝ) : |b (t+t) - (b t + b t)| ≤ η := by
    rw [show b (t+t) - (b t+b t) = L (t+t)-(L t+L t) by unfold b;ring]
    exact defectBound t
  have stay : Tracks f η n := by
    intro x
    obtain ⟨t,_,rfl⟩ := lift_small x
    rw [dist_eq_norm,← eq,← map_zsmul,← map_sub,zsmul_eq_mul]
    exact (circleMk_norm_le_abs _).trans (periodic_stability cb period near t)
  exact ⟨n,stay,fun _ k => unique_winding c s k stay⟩

theorem double_exact (c : Continuous f) :
    (∀ x, f (x+x) = f x + f x) ↔ ∃! n : ℤ, ∀ x, f x = n • x := by
  constructor
  · intro h
    have l : DoubleError f 0 := fun x => by rw [h,dist_self]
    simpa [Tracks] using (doubling_test c (by norm_num) l)
  rintro ⟨n,h,_⟩ x
  rw [h,h,smul_add]

/-- Both constants are sharp. The translated identity realizes equality
for every error below half, and the half-error cannot select an integer. -/
theorem sharp_test {r : ℝ} (p : 0 ≤ r) (s : r < 1/2) :
    (∃ f : S1 → S1, Continuous f ∧ DoubleError f r ∧
      (∀ x, dist (f x) x = r) ∧ (∀ m : ℤ, ∃ x, r ≤ dist (f x) (m • x))) ∧
    (∀ f : S1 → S1, DoubleError f (1/2) ∧ ∀ m, Tracks f (1/2) m) := by
  let t := circleMk r
  have len : ‖t‖ = r :=
    (circleMk_norm_eq_abs (by rw [abs_of_nonneg p]; exact s.le)).trans (abs_of_nonneg p)
  refine ⟨⟨fun x => x+t,continuous_id.add continuous_const,?_,?_,?_⟩,fun f =>
    ⟨fun _ => circle_span.1 _ _,fun _ _ => circle_span.1 _ _⟩⟩
  · intro x
    change dist (x+x+t) (x+t+(x+t)) ≤ r
    rw [dist_comm,dist_eq_norm,show x+t+(x+t)-(x+x+t) = t by abel,len]
  · intro x
    change dist (x+t) x = r
    rw [dist_eq_norm,add_sub_cancel_left,len]
  intro m
  exact ⟨0,by simp [t,circleMk_norm_eq_abs (show |r| ≤ 1/2 by
    rw [abs_of_nonneg p];exact s.le),abs_of_nonneg p]⟩

#print axioms unique_winding
#print axioms doubling_test
#print axioms double_exact
#print axioms sharp_test
end Motion
