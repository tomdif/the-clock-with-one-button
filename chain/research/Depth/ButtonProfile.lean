import Profile
import IntervalScore

/-! A modification of the one-button instrument. First take the interval
at a unit gap, then apply the gap only to its upper lattice. -/
noncomputable section
open w357961 v556251 v747052.Sub BranchContact ClockWitness Incidence
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PartitionTransport.Button
variable {T : v556251} {X Y W : T.Sub Unit}

def topPart (X Y W : T.Sub Unit) := (W ⊔ X) ⊓ (W ⊔ Y)
def basePart (X Y W : T.Sub Unit) := W ⊔ (X ⊓ Y)

theorem inside : basePart X Y W ≤ topPart X Y W :=
  le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)

theorem top_mem (hx : X ∈ T.L Unit) (hy : Y ∈ T.L Unit) (hw : W ∈ T.L Unit) :
    topPart X Y W ∈ T.L Unit :=
  (T.L Unit).inf_mem ((T.L Unit).sup_mem hw hx) ((T.L Unit).sup_mem hw hy)

theorem base_mem (hx : X ∈ T.L Unit) (hy : Y ∈ T.L Unit) (hw : W ∈ T.L Unit) :
    basePart X Y W ∈ T.L Unit :=
  (T.L Unit).sup_mem hw ((T.L Unit).inf_mem hx hy)

/-- The unmeasured tail at t is at most the old shifted score. -/
theorem tail_bound (hx : X ∈ T.L Unit) (hy : Y ∈ T.L Unit) (hw : W ∈ T.L Unit)
    {t : ℝ} (ht : 0 ≤ t) :
    (T.rel (topPart X Y W) (basePart X Y W)).toReal ≤
      (profile T (topPart X Y W) (basePart X Y W) t).toReal +
      (T.rel (topPart (T.w857491 t X) (T.w857491 t Y) W)
        (basePart (T.w857491 t X) (T.w857491 t Y) W)).toReal := by
  have cx := T.w455080 _ hx
  have cy := T.w455080 _ hy
  have cw := T.w455080 _ hw
  have tx := T.w181628 _ ht _ cx
  have ty := T.w181628 _ ht _ cy
  have tw := T.w181628 _ ht _ cw
  have h : T.w857491 t (topPart X Y W) ≤ topPart (T.w857491 t X) (T.w857491 t Y) W := by
    rw [topPart, w328765 t ((T.C Unit).sup_mem cw cx) ((T.C Unit).sup_mem cw cy),
      w268126 _ cw cx, w268126 _ cw cy]
    exact inf_le_inf (sup_le_sup_right tw _) (sup_le_sup_right tw _)
  have a := top_mem hx hy hw
  have b := base_mem hx hy hw
  have c := top_mem (w366062 t hx) (w366062 t hy) hw
  have d := base_mem (w366062 t hx) (w366062 t hy) hw
  have fin := w986126 a ((T.L Unit).sup_mem b (w366062 t a))
  unfold profile cut
  rw [← ENNReal.toReal_add fin (w986126 c d)]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,w986126 c d⟩)
  refine (T.w668624 _ _ _).trans (add_le_add le_rfl ?_)
  rw [T.w190774]
  exact (T.w473026 h _).trans (T.w895721 _ (sup_le_sup_left (inf_le_inf tx ty) W))

theorem gaussian_tail {s : ℝ} (hs : 0 < s) : call (2*s) (20*s) ≤ s/20 := by
  have moment : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  have hi : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [moment]; norm_num)
  calc
    _ ≤ ∫ z, (s/20) * z^2 ∂gaussianReal 0 1 := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun z => le_max_right _ _)) (hi.const_mul _)
      refine ae_of_all _ fun z => max_le ?_ (by positivity)
      linarith only [mul_nonneg hs.le (sq_nonneg (z-20))]
    _ = _ := by rw [integral_const_mul, moment,mul_one]

variable {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)
  {x y z u : Mark} {s : ℝ}

def upper (x y z : Mark) := topPart (D.R.U x) (D.R.U y) (D.R.U z)
def lower (x y z : Mark) := basePart (D.R.U x) (D.R.U y) (D.R.U z)
def readout (x y z : Mark) (t : ℝ) :=
  (profile D.R.T (upper D x y z) (lower D x y z) t).toReal

theorem old (h : Tripod Z x y z u s) (t : ℝ) :
    score Z p x y z 1 (-t) =
      (D.R.T.rel (topPart (D.R.T.w857491 t (D.R.U x)) (D.R.T.w857491 t (D.R.U y)) (D.R.U z))
        (basePart (D.R.T.w857491 t (D.R.U x)) (D.R.T.w857491 t (D.R.U y)) (D.R.U z))).toReal := by
  rw [scoreIsDefect D h]
  simp only [defect, imageJoin, times, Nat.cast_one, w872269, piece, neg_neg, neg_zero,
    w033000 (D.R.mem _ h.az), topPart, basePart]

theorem total (h : Tripod Z x y z u s) :
    score Z p x y z 1 0 = (D.R.T.rel (upper D x y z) (lower D x y z)).toReal := by
  simpa only [upper,lower,neg_zero,w033000 (D.R.mem _ h.ax),w033000 (D.R.mem _ h.ay)]
    using old D h 0

theorem far (h : Tripod Z x y z u s) (q : Nat.Primes) :
    score Z q x y z 1 (-(20*s)) ≤ s/10 := by
  rw [expanded h q (by decide : (1:ℕ) ≠ 0)]
  simp only [nu, Nat.cast_one, padicValInt.one, Nat.cast_zero, sub_zero]
  have g := reverseCall Z q h.ax h.ay (-(20*s))
  rw [h.xy,neg_neg] at g
  linarith only [g, gaussian_tail h.pos, lineLow h q (-(20*s)),planePair h q (-(20*s))]

theorem captured (h : Tripod Z x y z u s) : 27*s/250 ≤ readout D x y z (20*s) := by
  have a := center h p
  have b := far h p
  rw [total D h] at a
  rw [old D h] at b
  have t := tail_bound (D.R.w213857 h.ax) (D.R.w213857 h.ay) (D.R.w213857 h.az)
    (show 0 ≤ 20*s from by linarith [h.pos])
  unfold readout upper lower
  unfold upper lower at a
  linarith only [a,b,t]

theorem first : 27/5000 ≤ readout D coinX coinY coinZ 1 := by
  convert captured D (coins Z) using 1 <;> norm_num

#print axioms PartitionTransport.Button.tail_bound
#print axioms PartitionTransport.Button.old
#print axioms PartitionTransport.Button.total
#print axioms PartitionTransport.Button.captured
#print axioms PartitionTransport.Button.first
end PartitionTransport.Button
