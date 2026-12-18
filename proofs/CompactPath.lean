import Local

/-! Taking a limit in the compact image of a sweep requires no compactness of X. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

def Approx (a : X) (B T : Set X) (L ε : ℝ) : Set (ℝ → X) :=
  {f | f 0 ∈ B ∧ f 1 ∈ T} ∩
  ⋂ s : ℝ, ⋂ t : ℝ, {f | dist (f s) (f t) ≤ L*|s-t|+ε} ∩
    {f | dist (f s) a - dist (f t) a ≤ ε}

lemma approx_closed (a : X) (B T : Set X) (L ε : ℝ) (hb : IsClosed B) (ht : IsClosed T) : IsClosed (Approx a B T L ε) := by
  apply IsClosed.inter ((hb.preimage (continuous_apply 0)).inter (ht.preimage (continuous_apply 1)))
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro t
  exact (isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const).inter
    (isClosed_le (((continuous_apply s).dist continuous_const).sub
       ((continuous_apply t).dist continuous_const)) continuous_const)

lemma approx_le (a : X) (B T : Set X) (L : ℝ) {d e : ℝ} (de : d ≤ e) :
    Approx a B T L d ⊆ Approx a B T L e := by
  rintro f ⟨sep,steps⟩
  refine ⟨sep,mem_iInter.mpr fun s => mem_iInter.mpr fun t => ?_⟩
  obtain ⟨b,c⟩ := mem_iInter.mp (mem_iInter.mp steps s) t
  exact ⟨le_trans b (add_le_add_right de _),le_trans c de⟩

lemma pos_fin (t : Finset {r : ℝ // 0 < r}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ t, ε ≤ i.val := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1,one_pos, by simp⟩
  | @insert a u _ ih =>
    obtain ⟨d,h,k⟩ := ih
    refine ⟨min d a.val, lt_min h a.property,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|l
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (k i l)

lemma vanish_error {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε) : x ≤ y := by
  by_contra! lt
  linarith [h ((x-y)/2) (by linarith)]
/-- Compact image and bounded variation turn uniformly approximate paths
into one genuine path between the prescribed closed sets in one metric sphere. -/
theorem compact_path {K : Set X} (hK : IsCompact K) (a : X) {B T : Set X} {L : ℝ}
    (hb : IsClosed B) (ht : IsClosed T) (hl : 0 ≤ L)
    (seq : ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → X, (∀ s, f s ∈ K) ∧ f ∈ Approx a B T L ε) :
    ∃ f : ℝ → X, Continuous f ∧ (∀ t, f t ∈ K) ∧ f 0 ∈ B ∧ f 1 ∈ T ∧
      ∀ s t, dist (f s) a = dist (f t) a := by
  have pi : IsCompact {f : ℝ → X | ∀ s, f s ∈ K} :=
    isCompact_pi_infinite (ι:=ℝ) (X:=fun _ => X) (s:=fun _ => K) (fun _ => hK)
  let C := fun e : {r : ℝ // 0 < r} => Approx a B T L e.val
  have fin (t : Finset {r : ℝ // 0 < r}) :
      ({f : ℝ → X | ∀ s, f s ∈ K} ∩ ⋂ i ∈ t, C i).Nonempty := by
    obtain ⟨ε,hε,le⟩ := pos_fin t
    obtain ⟨f,hf,ok⟩ := seq ε hε
    exact ⟨f,hf,mem_iInter₂.mpr fun i hi => approx_le _ _ _ _ (le i hi) ok⟩
  obtain ⟨f,values,all⟩ := pi.inter_iInter_nonempty C (fun _ => approx_closed _ _ _ _ _ hb ht) fin
  have good (ε : ℝ) (e : 0 < ε) : f ∈ Approx a B T L ε := mem_iInter.mp all ⟨ε,e⟩
  have localStep (s t ε : ℝ) (e : 0 < ε) :
      dist (f s) (f t) ≤ L*|s-t|+ε ∧ dist (f s) a - dist (f t) a ≤ ε :=
    mem_iInter.mp (mem_iInter.mp (good ε e).2 s) t
  have lip (s t : ℝ) : dist (f s) (f t) ≤ L*|s-t| :=
    vanish_error (fun ε e => (localStep s t ε e).1)
  have fixed (s t : ℝ) : dist (f s) a ≤ dist (f t) a :=
    sub_nonpos.mp (vanish_error (fun ε e => by rw [zero_add]; exact (localStep s t ε e).2))
  have cont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro s ε e
    refine ⟨ε/(L+1), by positivity, ?_⟩
    intro t ht
    rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at ht
    exact (lip _ _).trans_lt (by linarith [abs_nonneg (t-s)])
  exact ⟨f,cont,values,(good 1 one_pos).1.1,(good 1 one_pos).1.2,
    fun s t => le_antisymm (fixed s t) (fixed t s)⟩

#print axioms compact_path
end Motion
