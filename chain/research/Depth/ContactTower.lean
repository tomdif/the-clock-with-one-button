import IntegralSlice12

/-!
A variable reference lattice for arithmetic contact. Neither member has to be
pure inside the standard lattice. All lengths are directed. The shift [1]
will be multiplication by p on the prime components.
-/
noncomputable section
open Filter Topology w357961 v556251
open scoped ENNReal
namespace PartitionTransport
variable {T : v556251} {ι : Type} [Fintype ι] {Y X : T.Sub ι}

def cut (T : v556251) (Y X : T.Sub ι) (s : ℝ) : T.Sub ι :=
  X ⊔ T.w857491 s Y

def window (T : v556251) (Y X : T.Sub ι) (s d : ℝ) : ℝ≥0∞ :=
  T.rel (cut T Y X s) (cut T Y X (s+d))

def layer (T : v556251) (Y X : T.Sub ι) (n : ℕ) : ℝ≥0∞ :=
  window T Y X n 1

theorem cut_anti (hy : Y ∈ T.C ι) (X : T.Sub ι) :
    Antitone (cut T Y X) :=
  fun _ _ h => sup_le_sup_left (w884251 h hy) X

/-- Measure each window in the same quotient of Y. -/
theorem translate (hy : Y ∈ T.C ι) (hx : X ∈ T.C ι)
    (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    window T Y X s d = T.rel Y (T.w857491 (-s) X ⊔ T.w857491 d Y) := by
  have h : T.w857491 (s+d) Y ≤ T.w857491 s Y := w884251 (by linarith) hy
  have e : (X ⊔ T.w857491 (s+d) Y) ⊔ T.w857491 s Y = cut T Y X s := by
    rw [cut,sup_assoc,sup_eq_right.mpr h]
  rw [window, ← e, cut, T.w190774, ← w530617 s hy
    ((T.C ι).sup_mem (T.w647272 _ _ hx) (T.w647272 _ _ hy)),
    w268126 _ (T.w647272 _ _ hx) (T.w647272 _ _ hy), ← w571527 _ _ hx,
    add_neg_cancel, w033000 hx, ← w571527 _ _ hy]

theorem decreasing (hy : Y ∈ T.C ι) (hx : X ∈ T.C ι) {d : ℝ} (hd : 0 ≤ d) :
    Antitone (fun s => window T Y X s d) := by
  intro s t h
  dsimp only
  rw [translate hy hx t hd, translate hy hx s hd]
  exact T.w895721 _ (sup_le_sup_right (w884251 (neg_le_neg h) hx) _)

theorem layer_anti (hy : Y ∈ T.C ι) (hx : X ∈ T.C ι) :
    Antitone (layer T Y X) :=
  fun _ _ h => decreasing hy hx zero_le_one (Nat.cast_le.mpr h)

theorem partial_sum (hy : Y ∈ T.C ι) (le : X ≤ Y) (N : ℕ) :
    ∑ n ∈ Finset.range N, layer T Y X n = T.rel Y (cut T Y X N) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, cut, Nat.cast_zero, w033000 hy,
      sup_eq_right.mpr le,T.w616425]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, layer, window, Nat.cast_succ]
    exact (T.rel_add (cut_anti hy X (by linarith : (n:ℝ) ≤ n+1))
      (sup_le le (T.w181628 _ (Nat.cast_nonneg n) _ hy))).symm

/-- The tail of the moving envelope disappears against each fixed truncation
of the standard lattice. This removes the purity restriction. -/
theorem recover (hy : Y ∈ T.C ι) (hx : X ∈ T.C ι) (le : X ≤ Y) :
    ∑' n : ℕ, layer T Y X n = T.rel Y X := by
  rw [ENNReal.tsum_eq_iSup_nat]
  simp_rw [partial_sum hy le]
  refine le_antisymm (iSup_le fun n => T.w895721 _ le_sup_left) ?_
  let b := ⨆ n : ℕ, T.rel Y (cut T Y X n)
  rw [T.w317171 Y hy X hx]
  refine iSup_le fun k => ?_
  have eq : Y ⊔ (X ⊔ T.w857491 k (T.o.pow ι)) = Y ⊔ T.w857491 k (T.o.pow ι) := by
    rw [← sup_assoc, sup_eq_left.mpr le]
  rw [sup_eq_left.mpr le, ← eq, T.w899563]
  have lim : Tendsto (fun n : ℕ => b + T.rel (T.w857491 n Y)
      (T.w857491 k (T.o.pow ι))) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add (w450649 hy k)
  refine ge_of_tendsto' lim fun n => ?_
  refine (T.w668624 _ (cut T Y X n) _).trans (add_le_add
    (le_iSup (fun m : ℕ => T.rel Y (cut T Y X m)) n) ?_)
  unfold cut
  simpa only [T.w616425, zero_add] using T.w168318 X X (T.w857491 n Y)
    (T.w857491 k (T.o.pow ι))

#print axioms PartitionTransport.translate
#print axioms PartitionTransport.decreasing
#print axioms PartitionTransport.layer_anti
#print axioms PartitionTransport.partial_sum
#print axioms PartitionTransport.recover
end PartitionTransport
