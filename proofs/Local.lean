import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-! A local bottleneck and free mobility force a uniform restriction on short distances. -/

open Set Metric
noncomputable section
namespace Motion

variable {X : Type*} [MetricSpace X]

/-- A unit-speed shortest path. Values outside the specified interval are ignored. -/
structure Leg (a b : X) (f : ℝ → X) : Prop where
  start : f 0 = a
  finish : f (dist a b) = b
  exactDist : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b),
    dist (f s) (f t) = |s - t|

def track (a b : X) (f : ℝ → X) := f '' Icc 0 (dist a b)

def Travel (X : Type*) [MetricSpace X] := ∀ a b : X, ∃ f, Leg a b f

def Mobile (X : Type*) [MetricSpace X] := ∀ a b : X, ∃ g : X ≃ᵢ X, g a = b

/-- A single unavoidable state for shortest trips between two open regions. -/
def Gate (X : Type*) [MetricSpace X] :=
  ∃ (a b x : X) (r : ℝ), 0 < r ∧ ∀ p q, dist p a < r → dist q b < r →
    ∀ f, Leg p q f → x ∈ track p q f

/-- The only choice of units. -/
def Span (X : Type*) [MetricSpace X] :=
  (∀ a b : X, dist a b ≤ 1/2) ∧ ∃ a b : X, dist a b = 1/2

def Thin (X : Type*) [MetricSpace X] :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x u v w : X, dist u x < ε → dist v x = dist u x →
    dist w x = dist u x → u = v ∨ u = w ∨ v = w

variable {a b : X} {f : ℝ → X}

lemma Leg.cont (h : Leg a b f) : ContinuousOn f (Icc 0 (dist a b)) := by
  apply Metric.continuousOn_iff.mpr
  intro t ht ε he
  exact ⟨ε, he, fun s hs hst => by rwa [h.exactDist s hs t ht, ← Real.dist_eq]⟩

lemma Leg.closed (h : Leg a b f) : IsClosed (track a b f) :=
  (isCompact_Icc.image_of_continuousOn h.cont).isClosed

lemma Leg.left (h : Leg a b f) {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    dist (f s) a = s := by
  have e := h.exactDist s hs 0 (left_mem_Icc.mpr dist_nonneg)
  rw [h.start, sub_zero, abs_of_nonneg hs.1] at e
  exact e

lemma Leg.right (h : Leg a b f) {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    dist (f s) b = dist a b - s := by
  have e := h.exactDist s hs (dist a b) (right_mem_Icc.mpr dist_nonneg)
  rw [h.finish, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at e
  exact e

lemma Leg.move (h : Leg a b f) (g : X ≃ᵢ X) : Leg (g a) (g b) (g ∘ f) := by
  constructor
  · simp [h.start]
  · simp only [Function.comp_apply, g.dist_eq, h.finish]
  · simp only [Function.comp_apply, g.dist_eq]
    exact h.exactDist

/-- A finite family of translates of one segment covers X. -/
lemma tracks_of_net (net : TotallyBounded (univ : Set (X × X))) (tr : Travel X) (mob : Mobile X) (gt : Gate X) :
    ∃ (a b : X) (f : ℝ → X) (G : Set (X ≃ᵢ X)), Leg a b f ∧ G.Finite ∧
      ∀ y, ∃ g ∈ G, y ∈ track (g a) (g b) (g ∘ f) := by
  classical
  obtain ⟨a, b, x, r, hr, pass⟩ := gt
  obtain ⟨f, hf⟩ := tr a b
  let ends : (X ≃ᵢ X) → X × X := fun g => (g a, g b)
  have tb : TotallyBounded (range ends) :=
    net.subset (subset_univ _)
  obtain ⟨S, sub, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb r hr
  choose h hh using (fun p : S => show ∃ g, ends g = p.val from sub p.property)
  let := fin.fintype
  refine ⟨a, b, f, range h, hf, finite_range _, ?_⟩
  intro y
  obtain ⟨g, hg⟩ := mob x y
  obtain ⟨p, hp, near⟩ := mem_iUnion₂.mp (cov (mem_range_self g))
  let i : S := ⟨p, hp⟩
  have close : dist (ends (h i)) (ends g) < r := by
    rw [hh, dist_comm]
    exact near
  rw [Prod.dist_eq, max_lt_iff] at close
  have ha : dist (g.symm (h i a)) a < r := by
    rw [← g.dist_eq, g.apply_symm_apply]
    exact close.1
  have hb : dist (g.symm (h i b)) b < r := by
    rw [← g.dist_eq, g.apply_symm_apply]
    exact close.2
  obtain ⟨s, hs, eq⟩ := pass _ _ ha hb _ ((hf.move (h i)).move g.symm)
  refine ⟨h i, mem_range_self _, s, ?_, ?_⟩
  · rwa [g.symm.dist_eq] at hs
  · rw [← hg, ← eq, Function.comp_apply, Function.comp_apply, g.apply_symm_apply, Function.comp_apply]

theorem finite_tracks [CompactSpace X] (tr : Travel X) (mob : Mobile X) (gt : Gate X) :
    ∃ (a b : X) (f : ℝ → X) (G : Set (X ≃ᵢ X)), Leg a b f ∧ G.Finite ∧
      ∀ y, ∃ g ∈ G, y ∈ track (g a) (g b) (g ∘ f) :=
  tracks_of_net isCompact_univ.totallyBounded tr mob gt

/-- All sufficiently small spheres have at most two points, uniformly in the center. -/
theorem thin_of_gate [CompactSpace X] (tr : Travel X) (mob : Mobile X) (gt : Gate X) :
    Thin X := by
  obtain ⟨a, b, f, G, hf, fin, cov⟩ := finite_tracks tr mob gt
  let : Nonempty X := ⟨a⟩
  let := fin.fintype
  let C : G → Set X := fun g => track (g.val a) (g.val b) (g.val ∘ f)
  have cover : ⋃ g, C g = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, h, hy⟩ := cov y
    exact mem_iUnion.mpr ⟨⟨g,h⟩, hy⟩
  obtain ⟨g, z, hz⟩ := nonempty_interior_of_iUnion_of_closed (f := C)
    (fun g => (hf.move g.val).closed) cover
  obtain ⟨ε, he, sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have inside := sub.trans interior_subset
  obtain ⟨s, hs, es⟩ := inside (mem_ball_self he)
  refine ⟨ε, he, ?_⟩
  intro x u v w hu hv hw
  obtain ⟨k, hk⟩ := mob x z
  have pair (y : X) (e : dist y x = dist u x) :
      k y = (g.val ∘ f) (s - dist u x) ∨ k y = (g.val ∘ f) (s + dist u x) := by
    have mem : k y ∈ ball z ε := by
      rwa [mem_ball, ← hk, k.dist_eq, e]
    obtain ⟨t, ht, et⟩ := inside mem
    have d := (hf.move g.val).exactDist t ht s hs
    rw [es, et, ← hk, k.dist_eq, e] at d
    rcases le_total t s with h | h
    · rw [abs_of_nonpos (by linarith)] at d
      left
      rwa [show s - dist u x = t by linarith, eq_comm]
    · rw [abs_of_nonneg (by linarith)] at d
      right
      rwa [show s + dist u x = t by linarith, eq_comm]
  have H (i j : X) (e : k i = k j) := k.injective e
  rcases pair u rfl with p|p <;> rcases pair v hv with q|q <;>
    rcases pair w hw with l|l <;> first
      | exact Or.inl (H u v (p.trans q.symm))
      | exact Or.inr (Or.inl (H u w (p.trans l.symm)))
      | exact Or.inr (Or.inr (H v w (q.trans l.symm)))

#print axioms finite_tracks
#print axioms thin_of_gate
end Motion
