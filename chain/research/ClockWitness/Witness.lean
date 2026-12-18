import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A six-reading separation test. All expectations permit arbitrary dependence. -/
open MeasureTheory
noncomputable section
namespace ClockWitness

/-- Symmetrize the two possible offsets and subtract both singleton means. -/
theorem symmetrize (x y t : ℝ) (ht : 0 ≤ t) :
    max x (y+t) + max y (x+t) - t - x - y = max |x-y| t := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private theorem sortedBound {a b c : ℝ} (u t : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (|a-b| + |b-c| + |c-a|)/2 + t ≤
      max |a-u| t + max |b-u| t + max |c-u| t := by
  rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr (hab.trans hbc))]
  linarith [le_max_left |a-u| t, neg_le_abs (a-u), le_max_right |b-u| t,
    le_max_left |c-u| t, le_abs_self (c-u)]

theorem rangeBound (x y z u t : ℝ) :
    (|x-y| + |y-z| + |z-x|)/2 + t ≤
      max |x-u| t + max |y-u| t + max |z-u| t := by
  rcases le_total x y with h|h
  · rcases le_total y z with k|k
    · exact sortedBound u t h k
    · rcases le_total x z with j|j
      · have a := sortedBound u t j k
        rw [abs_sub_comm x z, abs_sub_comm z y, abs_sub_comm y x] at a
        linarith only [a]
      · linarith only [sortedBound u t j h]
  · rcases le_total x z with k|k
    · have a := sortedBound u t h k
      rw [abs_sub_comm y x, abs_sub_comm x z, abs_sub_comm z y] at a
      linarith only [a]
    · rcases le_total y z with j|j
      · linarith only [sortedBound u t j k]
      · have a := sortedBound u t j h
        -- Rewrite the goal into the same orientation.
        rw [abs_sub_comm x y, abs_sub_comm y z, abs_sub_comm z x]
        linarith only [a]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y z u : Ω → ℝ}

def edge (μ : Measure Ω) (x y : Ω → ℝ) := ∫ ω, |x ω - y ω| ∂μ
def arm (μ : Measure Ω) (t : ℝ) (x u : Ω → ℝ) :=
  ∫ ω, max |x ω - u ω| t ∂μ

theorem expectedBound (t : ℝ) (hx : Integrable x μ) (hy : Integrable y μ)
    (hz : Integrable z μ) (hu : Integrable u μ) :
    (edge μ x y + edge μ y z + edge μ z x)/2 + t ≤
      arm μ t x u + arm μ t y u + arm μ t z u := by
  have xy := (hx.sub hy).abs
  have yz := (hy.sub hz).abs
  have zx := (hz.sub hx).abs
  have xu := (hx.sub hu).abs.sup (integrable_const t)
  have yu := (hy.sub hu).abs.sup (integrable_const t)
  have zu := (hz.sub hu).abs.sup (integrable_const t)
  have sum := (xy.add yz).add zx
  have h := integral_mono ((sum.div_const 2).add (integrable_const t))
    ((xu.add yu).add zu) (fun ω => rangeBound (x ω) (y ω) (z ω) (u ω) t)
  rw [integral_add' (sum.div_const 2) (integrable_const t), integral_div,
    integral_add' (xy.add yz) zx, integral_add' xy yz,
    integral_add' (xu.add yu) zu, integral_add' xu yu, integral_const] at h
  simpa [edge, arm] using h

def price (L H t : ℝ) := (3*L/2 + t - 3*H)*2/9
def radius (L H t : ℝ) := 3*(L - price L H t)/4

/-- Lower bound on uniform absolute error across all six statistics. -/
theorem sixLower {L H t ε : ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (hz : Integrable z μ) (hu : Integrable u μ)
    (e1 : |edge μ x y - L| ≤ ε) (e2 : |edge μ y z - L| ≤ ε)
    (e3 : |edge μ z x - L| ≤ ε) (h1 : |arm μ t x u - H| ≤ ε)
    (h2 : |arm μ t y u - H| ≤ ε) (h3 : |arm μ t z u - H| ≤ ε) :
    price L H t ≤ ε := by
  unfold price
  linarith only [expectedBound t hx hy hz hu, (abs_le.mp e1).1, (abs_le.mp e2).1,
    (abs_le.mp e3).1, (abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2]

/-- The cyclic rotations of (-r,0,r), with center 0, attain the bound.
Each edge sees the same three distances, and likewise for each arm. -/
theorem sixUpper {L H t : ℝ} (ht : 0 ≤ t) (hh : t ≤ H) (hl : 4*t ≤ 3*L)
    (hp : 0 ≤ price L H t) :
    let r := radius L H t
    |(|-r-0| + |0-r| + |r- -r|)/3 - L| = price L H t ∧
    |(max |-r| t + max |(0:ℝ)| t + max |r| t)/3 - H| = price L H t := by
  intro r
  have hr : t ≤ r := by unfold r radius price; linarith
  have hr0 := ht.trans hr
  rw [sub_zero, zero_sub, sub_neg_eq_add, abs_neg, abs_of_nonneg hr0,
    abs_of_nonneg (add_nonneg hr0 hr0), abs_zero, max_eq_left hr, max_eq_right ht]
  constructor
  · rw [show (r+r+(r+r))/3 - L = -price L H t by unfold r radius; ring,
      abs_neg, abs_of_nonneg hp]
  · rw [show (r+t+r)/3 - H = price L H t by unfold r radius price; ring, abs_of_nonneg hp]

/-- The companion identity needs no central label. -/
theorem fiveIdentity (x y z : ℝ) :
    max x y + max y z + max z x =
    max (max x y) z + max (max (x+y) (y+z)) (z+x) := by
  simp only [max_def]
  split_ifs <;> linarith

theorem fiveLower {p a b x y z u v ε : ℝ} (hs : x+y+z = u+v)
    (h1 : |x-p| ≤ ε) (h2 : |y-p| ≤ ε) (h3 : |z-p| ≤ ε)
    (h4 : |u-a| ≤ ε) (h5 : |v-b| ≤ ε) : (3*p-a-b)/5 ≤ ε := by
  linarith only [hs, (abs_le.mp h1).1, (abs_le.mp h2).1,
    (abs_le.mp h3).1, (abs_le.mp h4).2, (abs_le.mp h5).2]

end ClockWitness

#print axioms ClockWitness.symmetrize
#print axioms ClockWitness.rangeBound
#print axioms ClockWitness.expectedBound
#print axioms ClockWitness.sixLower
#print axioms ClockWitness.sixUpper
#print axioms ClockWitness.fiveIdentity
#print axioms ClockWitness.fiveLower
