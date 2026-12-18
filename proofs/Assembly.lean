import Fit

/-! No consistency between different experiments has been assumed. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X}

lemma fit_closed (a b : X) (S : Finset X) (r : ℝ) :
    IsClosed {f : X → S1 | Fit a b S r f} := by
  have eq : {f : X → S1 | Fit a b S r f} =
      ⋂ x ∈ S, ⋂ y ∈ S, {f : X → S1 | |dist x y - 2*dist a b*dist (f x) (f y)| ≤ r} := by
    ext f
    simp only [Fit,mem_iInter,mem_ofPred_eq]
  rw [eq]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro _
  exact isClosed_le (continuous_const.sub (continuous_const.mul
    ((continuous_apply x).dist (continuous_apply y)))).abs continuous_const

/-- Every finitely fitted metric has a single distance representation. -/
theorem assemble (h : Trials a b) :
    ∃ f : X → S1, ∀ x y, dist x y = 2*dist a b*dist (f x) (f y) := by
  classical
  let : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let I := Finset X × {r : ℝ // 0 < r}
  let C := fun i : I => {f : X → S1 | Fit a b i.1 i.2.val f}
  have finite (W : Finset I) : ((univ : Set (X → S1)) ∩ ⋂ i ∈ W, C i).Nonempty := by
    let S := W.biUnion Prod.fst
    obtain ⟨ε,pe,le⟩ := pos_fin (W.image Prod.snd)
    obtain ⟨f,fit⟩ := fit_sample h S ε pe
    refine ⟨f,mem_univ _,mem_iInter₂.mpr fun i hi => ?_⟩
    have sub : i.1 ⊆ S := fun _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
    intro x hx y hy
    exact (fit x (sub hx) y (sub hy)).trans (le _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨f,_,all⟩ := isCompact_univ.inter_iInter_nonempty C (fun i => fit_closed _ _ _ _) finite
  refine ⟨f,?_⟩
  intro x y
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply vanish_error
  intro ε pe
  have fit : Fit a b {x,y} ε f := mem_iInter.mp all (⟨{x,y},⟨ε,pe⟩⟩ : I)
  rw [zero_add]
  exact fit _ (by simp) _ (by simp)

#print axioms assemble
end Motion
