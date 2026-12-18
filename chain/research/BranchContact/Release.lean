import Neighbors
import Recursion
import Gaussian05

/-! Reassemble the existence argument of project-11 P/M14770 in the same environment
as the five readings. The final theorem has no input geometry or existence axiom. -/
open w357961 IntegerLine
noncomputable section
namespace BranchContact

theorem existence : Nonempty v827334 := by
  obtain ⟨c⟩ := v810778.w423685.w549186
  exact v174784.v452872 c

theorem realization : Nonempty v359527 := by
  obtain ⟨m⟩ := existence
  obtain ⟨W,_⟩ := MixedPrice.from_input m
  exact ⟨W⟩

/-- A chart of the unlabelled neighbor graph, and uniqueness of the two binary
operations defined by the step laws in that chart. -/
theorem rule {Z : v359527} {w : Report} (hw : Sound Z w) :
    ∃! A : Chart (linked w) 0 1,
      Laws A.next 0 (· + ·) (· * ·) ∧
      ∀ plus times, Laws A.next 0 plus times → plus = (· + ·) ∧ times = (· * ·) := by
  obtain ⟨A⟩ := original hw
  have ea : A.add = (· + ·) := funext fun a => funext fun b => (ordinary hw A a b).1
  have em : A.mul = (· * ·) := funext fun a => funext fun b => (ordinary hw A a b).2
  refine ⟨A,⟨?_,?_⟩,fun B _ => IntegerLine.unique B A⟩
  · rw [← ea, ← em]
    exact laws A
  · intro plus times h
    rw [← ea, ← em]
    exact uniqueLaws A h

theorem released :
    ∃ Z : v359527,
      (∀ (p : Nat.Primes) (n : ℕ), n ≠ 0 → ∀ k : ℕ,
        77/10000 < score Z p coinX coinY coinZ n k ↔ k = n.factorization p.val) ∧
      Sound Z (exactReport Z) ∧
      ∀ w : Report, Sound Z w →
        (∀ a b, linked w a b ↔ Adj a b) ∧
        ∃! A : Chart (linked w) 0 1,
          Laws A.next 0 (· + ·) (· * ·) ∧
          ∀ plus times, Laws A.next 0 plus times → plus = (· + ·) ∧ times = (· * ·) := by
  obtain ⟨Z⟩ := realization
  exact ⟨Z,calibrated Z,soundExact Z,fun _ hw => ⟨neighbors hw,rule hw⟩⟩

end BranchContact
#print axioms BranchContact.existence
#print axioms BranchContact.realization
#print axioms BranchContact.rule
#print axioms BranchContact.released
