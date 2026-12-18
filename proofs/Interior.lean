import Level
import Compose

/-! Every short nondegenerate geodesic contains an open ball. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X] {a b : X} {f : ℝ → X}

lemma scaled {D s : ℝ} (d : 0 ≤ D) (hs : s ∈ unitSq) : D*s ∈ Icc 0 D :=
  ⟨mul_nonneg d hs.1, mul_le_of_le_one_right d hs.2⟩

lemma leg_scaled (hf : Leg a b f) (ub : dist a b ≤ 1)
    {s t : ℝ} (hs : s ∈ unitSq) (ht : t ∈ unitSq) :
    dist (f (dist a b*s)) (f (dist a b*t)) ≤ |s-t| := by
  rw [hf.exactDist _ (scaled dist_nonneg hs) _ (scaled dist_nonneg ht),← mul_sub,abs_mul,
    abs_of_nonneg dist_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) ub

lemma sweep_lip {z : X} {g : ℝ → X} (hf : Leg a b f) (hg : Leg a z g)
    (ub : dist a b ≤ 1) (uz : dist a z ≤ 1)
    {s t u v : ℝ} (hs : s ∈ unitSq) (ht : t ∈ unitSq) (hu : u ∈ unitSq) (hv : v ∈ unitSq) :
    |dist (f (dist a b*s)) (g (dist a z*u)) - dist (f (dist a b*t)) (g (dist a z*v))| ≤
      |s-t|+|u-v| := by
  apply le_trans _ (add_le_add (leg_scaled hf ub hs ht) (leg_scaled hg uz hu hv))
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.mpr (dist_triangle4_right ..),
    sub_le_iff_le_add'.mpr (dist_triangle4_left ..)⟩

lemma leg_run (hf : Leg a b f) {s : ℝ → ℝ} (cs : Continuous s)
    (ins : ∀ i, s i ∈ unitSq) : Continuous (fun i => f (dist a b * s i)) :=
  hf.cont.comp_continuous (continuous_const.mul cs) (fun t => scaled dist_nonneg (ins t))
/-- The midpoint move sends a whole ball around the start into the track. -/
theorem middle (h : Reach X) (p : Parallel X) (tr : Travel X) (hf : Leg a b f)
    (ub : dist a b ≤ 1) {z : X} (close : dist a z < dist a b / 4) :
    (slide h a (f (dist a b / 2))).val z ∈ track a b f := by
  let D := dist a b
  let d := dist a z
  have pos : 0 < D := by unfold D; linarith [dist_nonneg (x:=a) (y:=z)]
  have uz : d ≤ 1 := by unfold d; linarith
  let x := f (D/2)
  let y := (slide h a x).val z
  change y ∈ track a b f
  by_contra outside
  obtain ⟨ρ,hρ,away⟩ := Metric.isOpen_iff.mp hf.closed.isOpen_compl y outside
  let η := min (D/8) (ρ/4)
  have he : 0 < η := by unfold η; positivity
  have small : η ≤ D/8 := min_le_left _ _
  have tiny : η ≤ ρ/4 := min_le_right _ _
  obtain ⟨g,hg⟩ := tr a z
  let G := fun s u => dist (f (D*s)) (g (d*u))
  have l (u : ℝ) (hu : u ∈ unitSq) : G 0 u < D/2 := by
    unfold G
    rw [mul_zero,hf.start,dist_comm,hg.left (scaled dist_nonneg hu)]
    have le := (scaled (show 0 ≤ d from dist_nonneg) hu).2
    change d < D / 4 at close
    linarith
  have r (u : ℝ) (hu : u ∈ unitSq) : D/2+η ≤ G 1 u := by
    unfold G
    rw [mul_one,show f D = b from hf.finish]
    have le : dist (g (d*u)) a ≤ d := by
      rw [hg.left (scaled dist_nonneg hu)]
      exact (scaled (show 0 ≤ d from dist_nonneg) hu).2
    have tri : D ≤ dist (g (d*u)) a + dist b (g (d*u)) := by
      rw [dist_comm b]
      exact dist_triangle_left _ _ _
    change d < D / 4 at close
    linarith
  obtain ⟨s,u,cs,cu,ins,inu,u0,u1,near,eq⟩ :=
    level_crossing G (fun _ _ => dist_nonneg)
      (fun _ hs _ ht _ hu _ hv => sweep_lip hf hg ub uz hs ht hu hv) he l r
  let v := fun i => ratio h a (f (D*s i)) (g (d*u i))
  have cont : Continuous v :=
    (ratio_cont h p a).comp ((leg_run hf cs ins).prodMk (leg_run hg cu inu))
  have step (i j : ℝ) : dist (v i) a = dist (v j) a := by
    unfold v
    rw [ratio_dist,ratio_dist]
    exact eq i j
  have same := still_parallel h p a v cont step
  unfold v ratio at same
  rw [u0,u1,mul_zero,mul_one,hg.start,show g d = z from hg.finish,slide_to] at same
  have end_eq : (slide h a (f (D*s 0))).val z = f (D*s 1) :=
    (move_point p _ _ ((slide_to h a (f (D*s 0))).trans same) z).trans (slide_to _ _ _)
  have distEnd : dist (f (D*s 1)) y = dist (f (D*s 0)) x := by
    unfold y
    rw [← end_eq,p _ _ z a,slide_to,slide_to]
  unfold G at near
  rw [mul_zero,hg.start,hf.left (scaled dist_nonneg (ins 0))] at near
  have hit : f (D*s 1) ∈ ball y ρ := by
    rw [mem_ball,distEnd]
    unfold x
    rw [hf.exactDist _ (scaled dist_nonneg (ins 0)) _ (show D/2 ∈ Icc 0 D from
      ⟨by linarith,by linarith⟩)]
    linarith
  exact away hit ⟨_,scaled dist_nonneg (ins 1),rfl⟩

/-- The composition assumption is used for the final passage from a
neighborhood in the domain to a neighborhood in the image. -/
theorem interior_ball (h : Reach X) (cl : Compose X) (tr : Travel X) (hf : Leg a b f)
    (pos : 0 < dist a b) (ub : dist a b ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ball (f (dist a b/2)) ε ⊆ track a b f := by
  let x := f (dist a b/2)
  let u := slide h a x
  let v := slide h x a
  have ret : u.val (v.val x) = x := by unfold u v; rw [slide_to,slide_to]
  obtain ⟨ε,he,ok⟩ := Metric.continuous_iff.mp v.property.1 x (dist a b/4) (by positivity)
  refine ⟨ε,he,?_⟩
  intro y hy
  have near := ok y (mem_ball.mp hy)
  rw [show v.val x = a from slide_to _ _ _,dist_comm] at near
  have hit : u.val (v.val y) ∈ track a b f :=
    middle h (parallel_of_compose h cl) tr hf ub near
  rwa [reverses cl u v ret y] at hit

#print axioms middle
#print axioms interior_ball
end Motion
