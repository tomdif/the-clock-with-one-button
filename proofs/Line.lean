import Branches

/-! With no bound on distance, every finite region lies along one geodesic.
A single pair of landmarks gives a consistent coordinate on all regions. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

lemma long_track (tr : Travel X) (mob : Mobile X) (infty : ¬ FiniteSpan X) (o : X) (r : ℝ) :
    ∃ (a b : X) (f : ℝ → X), Leg a b f ∧ 2*r < dist a b ∧ f (dist a b/2) = o := by
  unfold FiniteSpan at infty
  push Not at infty
  obtain ⟨x,y,xy⟩ := infty (2*r)
  obtain ⟨f,hf⟩ := tr x y
  obtain ⟨e,he⟩ := mob (f (dist x y/2)) o
  exact ⟨_,_,_,hf.move e,by rwa [e.dist_eq],by rwa [e.dist_eq,Function.comp_apply]⟩

theorem line_patches (tr : Travel X) (mob : Mobile X) (th : Thin X)
    (infty : ¬ FiniteSpan X) (o : X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : X → ℝ, ∀ x ∈ closedBall o r, ∀ y ∈ closedBall o r, dist x y = |q x - q y| := by
  obtain ⟨a,b,f,hf,hi,mid⟩ := long_track tr mob infty o r
  have cover (x : X) (h : x ∈ closedBall o r) : x ∈ track a b f := by
    by_contra bad
    have d := via_end tr th hf bad
      (show dist a b/2 ∈ Ioo 0 (dist a b) from ⟨by linarith,by linarith⟩)
    rw [mid] at d
    rw [mem_closedBall,d] at h
    apply (not_lt_of_ge h)
    exact lt_min (by linarith [dist_nonneg (x:=x) (y:=a)])
      (by linarith [dist_nonneg (x:=x) (y:=b)])
  refine ⟨fun x => dist x a,?_⟩
  intro x hx y hy
  obtain ⟨sx,ex⟩ := hf.read (cover x hx)
  obtain ⟨sy,ey⟩ := hf.read (cover y hy)
  have d := hf.exactDist _ sx _ sy
  rwa [ex,ey] at d

def axis (a b x : X) := (dist x a ^ 2 - dist x b ^ 2) / (2*dist a b)

theorem axis_iso (tr : Travel X) (mob : Mobile X) (th : Thin X)
    (infty : ¬ FiniteSpan X) {a b : X} (ne : a ≠ b) : Isometry (axis a b) := by
  apply Isometry.of_dist_eq
  intro x y
  let r := max (dist b a) (max (dist x a) (dist y a))
  have rb : dist b a ≤ r := le_max_left _ _
  have rx : dist x a ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have ry : dist y a ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have pos := dist_nonneg.trans rb
  obtain ⟨q,hq⟩ := line_patches tr mob th infty a pos
  have ma := mem_closedBall_self (x:=a) pos
  have mb := mem_closedBall.mpr rb
  have mx := mem_closedBall.mpr rx
  have my' := mem_closedBall.mpr ry
  have d := dist_pos.mpr ne
  rw [Real.dist_eq,axis,axis,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*dist a b),
    div_eq_iff (by positivity : 2*dist a b ≠ 0),hq x mx a ma,hq x mx b mb,
    hq y my' a ma,hq y my' b mb,hq x mx y my',hq a ma b mb]
  simp only [sq_abs]
  rw [show (q x - q a)^2 - (q x - q b)^2 - ((q y - q a)^2 - (q y - q b)^2) =
    (q x - q y)*(2*(q b-q a)) by ring,abs_mul,abs_mul,abs_sub_comm (q b),abs_of_pos (by norm_num : (0:ℝ) < 2)]
lemma onto_line (tr : Travel X) (mob : Mobile X) (infty : ¬ FiniteSpan X)
    (o : X) {q : X → ℝ} (e : Isometry q) : Function.Surjective q := by
  intro v
  by_cases eq : v = q o
  · exact ⟨o,eq.symm⟩
  let r := |v - q o|
  have pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr eq)
  obtain ⟨a,b,f,hf,hi,mid⟩ := long_track tr mob infty o r
  let m := dist a b / 2
  have l : m-r ∈ Icc 0 (dist a b) := by unfold m; constructor <;> linarith
  have z : m ∈ Icc 0 (dist a b) := by unfold m; constructor <;> linarith
  have t : m+r ∈ Icc 0 (dist a b) := by unfold m; constructor <;> linarith
  have test (s : ℝ) (hs : s ∈ Icc 0 (dist a b)) (hsr : |s-m| = r) :
      q (f s) = v ∨ q (f s) = 2*q o-v := by
    have d : |q (f s) - q o| = |v-q o| := by
      rw [← Real.dist_eq,e.dist_eq,← mid]
      change dist (f s) (f m) = |v - q (f m)|
      rw [hf.exactDist _ hs _ z,hsr,show f m = o from mid]
    rcases abs_eq_abs.mp d with h|h
    · left; linarith
    right; linarith
  rcases test _ l (by rw [abs_of_nonpos (by linarith)]; linarith) with hl|hl
  · exact ⟨_,hl⟩
  rcases test _ t (by rw [abs_of_nonneg (by linarith)]; linarith) with hr|hr
  · exact ⟨_,hr⟩
  have d := hf.exactDist _ l _ t
  rw [e.injective (hl.trans hr.symm),dist_self,abs_of_nonpos (by linarith)] at d
  linarith

theorem unbounded_line [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X)
    (infty : ¬ FiniteSpan X) : Nonempty (X ≃ᵢ ℝ) := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne X
  have mob := mobile_parallel h (parallel_of_compose h cl)
  have e := axis_iso tr mob (thin_of_composition tr h cl) infty ne
  exact ⟨⟨Equiv.ofBijective _ ⟨e.injective,onto_line tr mob infty a e⟩,e⟩⟩

#print axioms line_patches
#print axioms axis_iso
#print axioms unbounded_line
end Motion
