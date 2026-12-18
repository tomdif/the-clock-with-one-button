import Normal
import Witness

open MeasureTheory ProbabilityTheory ClockWitness
noncomputable section
namespace BranchContact

theorem tail {a : ℝ} (ha : 1 ≤ a) (s : ℝ) : call (2*s) a ≤ s^2 := by
  have moment : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  have hi : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [moment]; norm_num)
  calc
    _ ≤ ∫ z, s^2 * z^2 ∂gaussianReal 0 1 := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun z => le_max_right _ _)) (hi.const_mul _)
      refine ae_of_all _ fun z => max_le ?_ (by positivity)
      nlinarith [sq_nonneg (s*z-1)]
    _ = _ := by rw [integral_const_mul, moment, mul_one]

def balance (a b c d e : ℝ) := a+b+c-d-e

/-- The first pair and the two-dimensional maximum both receive the same correction. -/
theorem scalar (x y z v : ℝ) :
    balance (max x y + v) (max y z) (max z x)
      (max (max x y) z) (max (max (x+y) (y+z)) (z+x) + v) = 0 := by
  unfold balance
  linarith only [fiveIdentity x y z]

theorem stable {a b c d e a' b' c' d' e' ε : ℝ}
    (h₁ : |a'-a| ≤ ε) (h₂ : |b'-b| ≤ ε) (h₃ : |c'-c| ≤ ε)
    (h₄ : |d'-d| ≤ ε) (h₅ : |e'-e| ≤ ε) :
    |balance a' b' c' d' e' - balance a b c d e| ≤ 5 * ε := by
  simp only [balance, abs_le] at *
  constructor <;> linarith

end BranchContact
#print axioms BranchContact.tail
#print axioms BranchContact.scalar
#print axioms BranchContact.stable
