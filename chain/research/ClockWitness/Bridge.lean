import IntegralSlice13
import Witness
import Normal

/-! Direct reference to the working conditions in the cleaned arithmetic source.
    A place is either the global functional J or one of the finite Δₚ. -/
open MeasureTheory w357961 w357961.w903466
open scoped NNReal
noncomputable section
namespace ClockWitness
abbrev Label := w142571 v642603
abbrev Part := v973332 v642603
abbrev Place := Option Nat.Primes
def panel (Z : v359527) (p : Place) : w473935 v642603 :=
  match p with
  | none => Z.J
  | some q => Z.Δ q.val

def readPair (Z : v359527) (p : Place) (x y : Label) (t : ℝ) : ℝ :=
  panel Z p (w911996.v908891 x y t) + panel Z p (w911996.v908891 y x t) - t

theorem directed (Z : v359527) (p : Place) {x y : Label}
    (hx : x.v818032) (hy : y.v818032) (t : ℝ) :
    panel Z p (w911996.v908891 x y t) = t + call (dist (Z.F x) (Z.F y)) t := by
  change _ = t + w480239 (dist (Z.F x) (Z.F y)) t
  rw [← w083745.w773961 Z hx hy]
  cases p with
  | none => rfl
  | some q => exact Z.w845403 q.2 (Z.w391324 q.2).some.R hx hy t

theorem symmetric (Z : v359527) (p : Place) {x y : Label}
    (hx : x.v818032) (hy : y.v818032) (t : ℝ) :
    readPair Z p x y t = t + 2*call (dist (Z.F x) (Z.F y)) t := by
  rw [readPair, directed Z p hx hy, directed Z p hy hx, dist_comm]
  ring

structure Tripod (Z : v359527) (x y z u : Label) (s : ℝ) : Prop where
  pos : 0 < s
  ax : x.v818032
  ay : y.v818032
  az : z.v818032
  au : u.v818032
  xy : dist (Z.F x) (Z.F y) = 2*s
  yz : dist (Z.F y) (Z.F z) = 2*s
  zx : dist (Z.F z) (Z.F x) = 2*s
  xu : dist (Z.F x) (Z.F u) = s
  yu : dist (Z.F y) (Z.F u) = s
  zu : dist (Z.F z) (Z.F u) = s

/-- All six readings can even be taken at different places. -/
theorem separation {Z : v359527} {x y z u : Label} {s ε : ℝ}
    (h : Tripod Z x y z u s) (p q r i j k : Place)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b c d : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ)
    (e1 : |edge μ a b - readPair Z p x y 0| ≤ ε)
    (e2 : |edge μ b c - readPair Z q y z 0| ≤ ε)
    (e3 : |edge μ c a - readPair Z r z x 0| ≤ ε)
    (e4 : |arm μ (2*s/5) a d - readPair Z i x u (2*s/5)| ≤ ε)
    (e5 : |arm μ (2*s/5) b d - readPair Z j y u (2*s/5)| ≤ ε)
    (e6 : |arm μ (2*s/5) c d - readPair Z k z u (2*s/5)| ≤ ε) :
    52*s/1125 ≤ ε := by
  rw [symmetric Z p h.ax h.ay, h.xy] at e1
  rw [symmetric Z q h.ay h.az, h.yz] at e2
  rw [symmetric Z r h.az h.ax, h.zx] at e3
  rw [symmetric Z i h.ax h.au, h.xu] at e4
  rw [symmetric Z j h.ay h.au, h.yu] at e5
  rw [symmetric Z k h.az h.au, h.zu] at e6
  have bnd := sixLower ha hb hc hd e1 e2 e3 e4 e5 e6
  unfold price at bnd
  linarith only [bnd, normalGap h.pos.le]

abbrev tag (a : Part) := w142571.F a
abbrev middle (a : Part) := (tag a).v563462 (1/2)

private theorem tag_ok {I : Finset v642603} {a : Part} (ha : a.w662836 I) :
    (tag a).v818032 := ⟨I, w142571.w861120 ha⟩

private theorem outer_dist (A : w058570 ℚ) {I : Finset v642603} {a b d : Part}
    {s : ℝ} (hs : 0 < s) (ha : a.w662836 I) (hb : b.w662836 I)
    (ea : w536605 I a = 2*s^2) (eb : w536605 I b = 2*s^2)
    (ed : w536605 I d = 4*s^2) (hab : a ⊓ b = d) :
    dist (A.F (tag a)) (A.F (tag b)) = 2*s := by
  have w := A.w619944 ha hb (Or.inr (Or.inr (by rw [hab, ea, eb, ed]; ring)))
  rw [hab, ea, eb, ed] at w
  unfold tag
  nlinarith [dist_nonneg (x := A.F (w142571.F a)) (y := A.F (w142571.F b))]

private theorem inner_dist (A : w058570 ℚ) {I : Finset v642603} {a d : Part} {s : ℝ}
    (hs : 0 < s) (ha : a.w662836 I) (hd : d.w662836 I)
    (ea : w536605 I a = 2*s^2) (ed : w536605 I d = 4*s^2) (hda : d ≤ a) :
    dist (A.F (tag a)) (A.F (middle d)) = s := by
  have c := w142571.w617725 hd hda
  have u := w142571.w617725 ha le_rfl
  have v := w142571.w617725 hd le_rfl
  have scale := A.scale (1/2 : ℝ≥0) (tag d) (by norm_num) (tag_ok hd)
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at scale
  have w : dist (A.F (tag a)) (A.F (middle d)) ^ 2 = s^2 := by
    rw [dist_comm, middle, scale, v758105, w889675, w126598]
    unfold tag
    rw [mul_pow, ← w206583, ← w206583, A.w478081 v.1, A.w478081 u.1, A.w478081 c.1,
      v.2, u.2, c.2, ed, ea]
    norm_num
    ring
  nlinarith [dist_nonneg (x := A.F (tag a)) (y := A.F (middle d))]

/-- Three pairwise complementary observations on one finite board.
No assumption on a triple intersection, on density or on uniqueness. -/
theorem of_partitions (Z : v359527) {I : Finset v642603} {a b c d : Part} {s : ℝ}
    (hs : 0 < s) (ha : a.w662836 I) (hb : b.w662836 I) (hc : c.w662836 I) (hd : d.w662836 I)
    (ea : w536605 I a = 2*s^2) (eb : w536605 I b = 2*s^2)
    (ec : w536605 I c = 2*s^2) (ed : w536605 I d = 4*s^2)
    (ab : a ⊓ b = d) (bc : b ⊓ c = d) (ca : c ⊓ a = d) :
    Tripod Z (tag a) (tag b) (tag c) (middle d) s :=
  ⟨hs, tag_ok ha, tag_ok hb, tag_ok hc, ⟨I, (w142571.w861120 hd).v563462 (by norm_num)⟩,
    outer_dist Z.w554418 hs ha hb ea eb ed ab, outer_dist Z.w554418 hs hb hc eb ec ed bc,
    outer_dist Z.w554418 hs hc ha ec ea ed ca,
    inner_dist Z.w554418 hs ha hd ea ed (ab ▸ inf_le_left),
    inner_dist Z.w554418 hs hb hd eb ed (bc ▸ inf_le_left),
    inner_dist Z.w554418 hs hc hd ec ed (ca ▸ inf_le_left)⟩
end ClockWitness
#print axioms ClockWitness.directed
#print axioms ClockWitness.symmetric
#print axioms ClockWitness.of_partitions
#print axioms ClockWitness.separation
