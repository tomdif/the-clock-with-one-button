import Resolution
import Integers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A finite capacity is enough to force both the metric and the ring. -/
open MeasureTheory Metric Set CircleIntegerGeometry
noncomputable section
namespace Motion
variable {X : Type*} [MetricSpace X]

theorem circle_budget : Budget S1 := by
  let : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  refine ⟨fun s => volume.real s, measureReal_nonneg, ?_, ?_⟩
  · exact fun _ _ h => measureReal_mono h
  intro S x r hr hb hd
  rw [measureReal_union hd measurableSet_closedBall,
    measureReal_def volume (closedBall x r), AddCircle.volume_closedBall,
    min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]
  linarith

theorem reconstruction [CompactSpace X] (sc : Span X) (tr : Travel X)
    (mob : Mobile X) (h : Budget X) :
    Nonempty (X ≃ᵢ S1) ∧ ∃! n : Rule X ≃ ℤ, Reads n := by
  have gt := budget_gate sc tr h
  exact ⟨forced_circle sc tr mob gt, forced_integers sc tr mob gt⟩

theorem realized :
    CompactSpace S1 ∧ Span S1 ∧ Travel S1 ∧ Mobile S1 ∧ Budget S1 ∧
      ∃! n : Rule S1 ≃ ℤ, Reads n := by
  let : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  exact ⟨inferInstance, circle_span, circle_travel, circle_mobile, circle_budget,
    (reconstruction circle_span circle_travel circle_mobile circle_budget).2⟩

#print axioms circle_budget
#print axioms reconstruction
#print axioms realized
end Motion
