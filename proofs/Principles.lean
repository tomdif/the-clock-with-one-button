import Observations

/-! A statement entirely in the metric language. The finite packing cost is
intrinsic. A volume function is constructed during the proof. -/

open Set Metric MeasureTheory CircleIntegerGeometry
noncomputable section
namespace Motion
variable {X : Type*} [MetricSpace X]

/-- A finite packing and its total radius. Each step adds one disjoint closed ball. -/
inductive Packed : Set X → ℝ → Prop
  | nil : Packed ∅ 0
  | insert {S : Set X} {s : ℝ} (prev : Packed S s) (x : X) (r : ℝ)
      (pos : 0 < r) (size : r ≤ 1/2) (dis : Disjoint S (closedBall x r)) :
      Packed (S ∪ closedBall x r) (s+r)

/-- There is no fixed upper bound on the number of balls. -/
def Bound (X : Type*) [MetricSpace X] (B : ℝ) :=
  ∀ (S : Set X) (s : ℝ), Packed S s → s ≤ B

def loads (U : Set X) : Set ℝ := {s | ∃ S ⊆ U, Packed S s}

lemma available (U : Set X) : (loads U).Nonempty := ⟨0, ∅, empty_subset _, .nil⟩

theorem cost_of_packing {B : ℝ} (b : Bound X B) : Budget X := by
  have bounded (U : Set X) : BddAbove (loads U) := by
    refine ⟨B, ?_⟩
    rintro s ⟨S,_,h⟩
    exact b S s h
  refine ⟨fun U => sSup (loads U), ?_, ?_, ?_⟩
  · exact le_csSup (bounded _) ⟨∅, empty_subset _, .nil⟩
  · intro U W sub
    apply csSup_le (available U)
    rintro s ⟨S, hS, h⟩
    exact le_csSup (bounded W) ⟨S, hS.trans sub, h⟩
  intro U x r pos size dis
  apply le_sub_iff_add_le.mp
  apply csSup_le (available U)
  rintro s ⟨S,hS,h⟩
  apply le_sub_iff_add_le.mpr
  exact le_csSup (bounded _) ⟨_, union_subset_union_left _ hS,
    .insert h x r pos size (dis.mono_left hS)⟩

theorem packing_of_cost (cap : Budget X) : ∃ B, Bound X B := by
  obtain ⟨V,c⟩ := cap
  refine ⟨V univ, ?_⟩
  intro S s h
  apply le_trans _ (c.mono (subset_univ S))
  induction h with
  | nil => exact c.base
  | insert _ x r pos size dis ih =>
    exact (add_le_add_left ih r).trans (c.charge _ x r pos size dis)

theorem least_possible (sc : Span X) {B : ℝ} (b : Bound X B) : 1/2 ≤ B := by
  obtain ⟨_,x,_,_⟩ := sc
  have r := b _ _ (.insert .nil x (1/2) (by norm_num) le_rfl (by simp))
  simpa using r

/-- The circle attains the smallest possible bound. -/
theorem minimum_circle : Bound S1 (1/2) := by
  let : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  intro S s h
  have vol : volume.real S = 2*s := by
    induction h with
    | nil => simp
    | insert _ x r hr size dis ih =>
      rw [measureReal_union dis measurableSet_closedBall, ih, measureReal_def volume
        (closedBall x r), AddCircle.volume_closedBall, min_eq_right (by linarith),
        ENNReal.toReal_ofReal (by linarith)]
      ring
  have sub : S ⊆ closedBall (0:S1) (1/2) := fun z _ => mem_closedBall.mpr (circle_span.1 _ _)
  have lim := measureReal_mono (μ := volume) sub
  rw [vol, measureReal_def, AddCircle.volume_closedBall] at lim
  norm_num at lim
  linarith

/-- Isometries transport every finite packing with its cost unchanged. -/
theorem transport {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) {S : Set X} {s : ℝ}
    (p : Packed S s) : Packed (e '' S) s := by
  induction p with
  | nil => rw [image_empty]; exact .nil
  | @insert S s _ x r pos size dis ih =>
    have eq : e '' closedBall x r = closedBall (e x) r := by
      ext y
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [mem_closedBall, e.dist_eq, ← mem_closedBall]
      constructor
      · rintro ⟨u, hu, eq⟩
        exact e.injective eq ▸ hu
      exact fun hz => ⟨z,hz,rfl⟩
    rw [image_union, eq]
    apply Packed.insert ih _ _ pos size
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hz'
    rw [mem_closedBall,e.dist_eq, ← mem_closedBall] at hz'
    exact Set.disjoint_left.mp dis hz hz'

/-- Finite packing capacity has no intermediate cases under these hypotheses. -/
theorem sharp_bound [CompactSpace X] (sc : Span X) (tr : Travel X)
    (mob : Mobile X) (finite : ∃ B, Bound X B) : Bound X (1/2) := by
  obtain ⟨_, b⟩ := finite
  obtain ⟨⟨e⟩,_⟩ := reconstruction sc tr mob (cost_of_packing b)
  exact fun _ _ h => minimum_circle _ _ (transport e h)

/-- Uniqueness for two spaces with unrelated capacity bounds. -/
theorem one_geometry {Y : Type*} [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    (sx : Span X) (tx : Travel X) (mx : Mobile X) (px : ∃ B, Bound X B)
    (sy : Span Y) (ty : Travel Y) (my : Mobile Y) (py : ∃ B, Bound Y B) :
    Nonempty (X ≃ᵢ Y) := by
  obtain ⟨_,bx⟩ := px
  obtain ⟨_,by'⟩ := py
  exact unique_metric sx tx mx (budget_gate sx tx (cost_of_packing bx))
    sy ty my (budget_gate sy ty (cost_of_packing by'))

/-- A metric verdict and a unique arithmetic on the unpointed space. -/
theorem from_distances [CompactSpace X] (sc : Span X) (tr : Travel X)
    (mob : Mobile X) (finite : ∃ B, Bound X B) :
    Nonempty (X ≃ᵢ S1) ∧ Bound X (1/2) ∧
    ∃! n : Rule X ≃ ℤ, Reads n ∧
      (∀ F, n F ≠ 0 → Nat.card (Erased F) = (n F).natAbs) ∧
      (∀ F G, Erased F ⊆ Erased G ↔ n F ∣ n G) ∧
      (∀ F G, Before F G ↔ n F ≤ n G) := by
  obtain ⟨_, b⟩ := finite
  obtain ⟨e,n⟩ := arithmetic sc tr mob (cost_of_packing b)
  exact ⟨e, sharp_bound sc tr mob ⟨_,b⟩, n⟩

#print axioms cost_of_packing
#print axioms packing_of_cost
#print axioms least_possible
#print axioms minimum_circle
#print axioms transport
#print axioms sharp_bound
#print axioms one_geometry
#print axioms from_distances
end Motion
