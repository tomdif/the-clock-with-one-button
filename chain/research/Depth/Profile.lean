import ContactTower

/-! Quantitative statements for every full pair, including the three-label
quotient. The total mass of the positive length law is the first layer. -/
noncomputable section
open Filter Topology w357961 v556251
open scoped ENNReal
namespace PartitionTransport
variable {T : v556251} {ι : Type} [Fintype ι] {Y X : T.Sub ι}

theorem window_bound (hy : Y ∈ T.L ι) (hx : X ∈ T.L ι) (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    window T Y X s d ≤ ENNReal.ofReal (d * Fintype.card ι) := by
  have cy := T.w455080 _ hy
  rw [translate cy (T.w455080 _ hx) s hd]
  apply (T.w895721 Y le_sup_right).trans
  rw [v517067.w623840 hy (w366062 _ hy) (T.w181628 _ hd _ cy), w823448 d hy,
     sub_sub_cancel]

def profile (T : v556251) (Y X : T.Sub ι) (s : ℝ) := T.rel Y (cut T Y X s)

theorem increments (hy : Y ∈ T.C ι) (le : X ≤ Y) {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    profile T Y X (s+d) = profile T Y X s + window T Y X s d :=
  T.rel_add (cut_anti hy X (le_add_of_nonneg_right hd)) (sup_le le (T.w181628 _ hs _ hy))

theorem profile_volume (hy : Y ∈ T.L ι) (hx : X ∈ T.L ι) (le : X ≤ Y)
    {s : ℝ} (hs : 0 ≤ s) :
    (profile T Y X s).toReal =
      T.tow738040.w907786 Y - T.tow738040.w907786 (cut T Y X s) := by
  have h : cut T Y X s ≤ Y := sup_le le (T.w181628 s hs _ (T.w455080 _ hy))
  unfold cut at h
  have e := w629995 hy ((T.L ι).sup_mem hx (w366062 s hy))
  rw [v498322, T.w644840 h, ENNReal.toReal_zero, sub_zero] at e
  exact e

def mass (T : v556251) (Y X : T.Sub ι) (n : ℕ) : ℝ≥0∞ :=
  layer T Y X n - layer T Y X (n+1)

/-- Recover every tail of the discrete measure. Atom n denotes length n+1. -/
theorem tail (hy : Y ∈ T.L ι) (hx : X ∈ T.L ι) (le : X ≤ Y) (m : ℕ) :
    ∑' n : ℕ, mass T Y X (m+n) = layer T Y X m := by
  have cy := T.w455080 _ hy
  have cx := T.w455080 _ hx
  have dec := layer_anti cy cx
  have eq : ∀ k, (∑ n ∈ Finset.range k, mass T Y X (m+n)) + layer T Y X (m+k)
      = layer T Y X m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, mass, ← Nat.add_assoc m k 1,
        tsub_add_cancel_of_le (dec (Nat.le_succ _))]
      exact ih
  have finite : (∑' n, layer T Y X n) ≠ ∞ := (recover cy cx le).symm ▸ w986126 hy hx
  have lim : Tendsto (fun n => layer T Y X (m+n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top finite).comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => m+n) (fun n => Nat.le_add_left n m) tendsto_id)
  have hs := (ENNReal.summable (f := fun n => mass T Y X (m+n))).hasSum.tendsto_sum_nat
  have he := hs.add lim
  rw [add_zero] at he
  simp_rw [eq] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem first_moment (hy : Y ∈ T.L ι) (hx : X ∈ T.L ι) (le : X ≤ Y) :
    (∑' m : ℕ, ∑' n : ℕ, mass T Y X (m+n)) = T.rel Y X := by
  simp_rw [tail hy hx le]
  exact recover (T.w455080 _ hy) (T.w455080 _ hx) le

#print axioms PartitionTransport.window_bound
#print axioms PartitionTransport.increments
#print axioms PartitionTransport.profile_volume
#print axioms PartitionTransport.tail
#print axioms PartitionTransport.first_moment
end PartitionTransport
