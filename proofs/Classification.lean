import Routes
import Basis

/-! Reconstruction without a distinguished origin, orientation or operation on X. -/
open Set Metric CircleIntegerGeometry
noncomputable section
namespace Motion
variable {X : Type*} [MetricSpace X] {a b : X} {f : ℝ → X}

open Classical in
def chart (a b : X) (f : ℝ → X) (x : X) :=
  if x ∈ track a b f then circleMk (dist x a) else circleMk (-dist x a)

lemma chart_on (h : Leg a b f) {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    chart a b f (f s) = circleMk s := by
  rw [chart, ite_eq_left (show f s ∈ track a b f from ⟨_, hs, rfl⟩), h.left hs]

lemma across_dist (tr : Travel X) (th : Thin X) (B : ∀ u v : X, dist u v ≤ 1/2)
    (D : dist a b = 1/2) (h : Leg a b f) {x y : X}
    (hx : x ∈ track a b f) (hy : y ∉ track a b f) :
    dist (chart a b f x) (chart a b f y) = dist x y := by
  have bound : ∀ u v : X, dist u v ≤ dist a b := by rw [D]; exact B
  have comp := antipodal tr th bound h y
  obtain ⟨s, hs, rfl⟩ := hx
  have st : s ∈ Icc (0:ℝ) (1/2) := D ▸ hs
  rw [chart_on h hs, chart, ite_eq_right hy, across st ⟨dist_nonneg,B y a⟩]
  rcases hs.1.eq_or_lt with e|e
  · rw [← e, h.start, dist_comm a y, min_eq_left (by linarith [B y a]), zero_add]
  rcases hs.2.eq_or_lt with p|p
  · rw [p, h.finish, dist_comm b y, min_eq_right (by linarith [dist_nonneg (x:=y) (y:=a)])]
    linarith
  rw [dist_comm (f s) y, via_end tr th h hy (show s ∈ Ioo 0 (dist a b) from ⟨e,p⟩)]
  congr 1 <;> linarith
theorem chart_isometry (tr : Travel X) (th : Thin X)
    (B : ∀ u v : X, dist u v ≤ 1/2) (D : dist a b = 1/2) (h : Leg a b f) :
    Isometry (chart a b f) := by
  apply Isometry.of_dist_eq
  intro x y
  by_cases hx : x ∈ track a b f
  · by_cases hy : y ∈ track a b f
    · obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hy
      rw [chart_on h hs, chart_on h ht, h.exactDist s hs t ht]
      exact short s t (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    exact across_dist tr th B D h hx hy
  by_cases hy : y ∈ track a b f
  · rw [dist_comm, dist_comm x y]
    exact across_dist tr th B D h hy hx
  rw [chart, chart, ite_eq_right hx, ite_eq_right hy,
      short _ _ (by rw [abs_le]; constructor <;> linarith [B x a,B y a, dist_nonneg (x:=x) (y:=a), dist_nonneg (x:=y) (y:=a)]),
      dist_comm x a, dist_comm y a]
  rcases le_total (dist a x) (dist a y) with le|le
  · rw [other_side tr th h hx hy le (by rw [D]; exact B a y), abs_of_nonneg (by linarith)]
    linarith
  rw [dist_comm x y, other_side tr th h hy hx le (by rw [D]; exact B a x),
      abs_of_nonpos (by linarith)]
  linarith

theorem chart_onto (tr : Travel X) (mob : Mobile X) (th : Thin X)
    (B : ∀ u v : X, dist u v ≤ 1/2) (D : dist a b = 1/2) (h : Leg a b f) :
    Function.Surjective (chart a b f) := by
  intro y
  have hi : ‖y‖ ≤ dist a b := by
    rw [D, ← dist_zero_right]
    exact circle_span.1 _ _
  have hu := chart_on h (show ‖y‖ ∈ Icc 0 (dist a b) from ⟨norm_nonneg _, hi⟩)
  rcases two_choices y with e|e
  · exact ⟨_,hu.trans e.symm⟩
  rcases (norm_nonneg y).eq_or_lt with l | l
  · rw [← l, neg_zero, l] at e
    exact ⟨_,hu.trans e.symm⟩
  rcases hi.eq_or_lt with r | r
  · rw [r, D, circle_ends, ← D, ← r] at e
    exact ⟨_,hu.trans e.symm⟩
  have bound : ∀ u v : X, dist u v ≤ dist a b := by rw [D]; exact B
  obtain ⟨z, hz, eq⟩ := other_exists tr mob th bound h
    (show ‖y‖ ∈ Ioo 0 (dist a b) from ⟨l,r⟩)
  exact ⟨z, by rw [chart, ite_eq_right hz, eq]; exact e.symm⟩

/-- The space is forced up to isometry. No prior structure on X beyond its metric. -/
theorem forced_circle [CompactSpace X] (sc : Span X) (tr : Travel X)
    (mob : Mobile X) (gt : Gate X) : Nonempty (X ≃ᵢ S1) := by
  obtain ⟨B,a,b,D⟩ := sc
  obtain ⟨f,h⟩ := tr a b
  have th := thin_of_gate tr mob gt
  have e := chart_isometry tr th B D h
  have surj := chart_onto tr mob th B D h
  exact ⟨⟨Equiv.ofBijective _ ⟨e.injective,surj⟩, e⟩⟩

theorem unique_metric {Y : Type*} [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    (sx : Span X) (tx : Travel X) (mx : Mobile X) (gx : Gate X)
    (sy : Span Y) (ty : Travel Y) (my : Mobile Y) (gy : Gate Y) :
    Nonempty (X ≃ᵢ Y) := by
  obtain ⟨e⟩ := forced_circle sx tx mx gx
  obtain ⟨g⟩ := forced_circle sy ty my gy
  exact ⟨e.trans g.symm⟩

#print axioms chart_isometry
#print axioms chart_onto
#print axioms forced_circle
#print axioms unique_metric
end Motion
