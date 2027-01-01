import ButtonProfile

/-! Recover a chosen number of levels by ordering a single row of
readings at fixed zero offset. No estimate on the exact Gaussian CDF. -/
noncomputable section
open w357961 v556251 v747052.Sub BranchContact ClockWitness Incidence
open scoped ENNReal
namespace PartitionTransport.Button
section Real
variable {T : v556251} {Y X : T.Sub Unit}

def value (T : v556251) (Y X : T.Sub Unit) (s : ℝ) :=
  (profile T Y X s).toReal

theorem finite (hy : Y ∈ T.L Unit) (hx : X ∈ T.L Unit) (s : ℝ) :
    profile T Y X s ≠ ∞ :=
  w986126 hy ((T.L Unit).sup_mem hx (w366062 s hy))

theorem monotone (hy : Y ∈ T.L Unit) (hx : X ∈ T.L Unit) :
    Monotone (value T Y X) :=
  fun _ _ h => ENNReal.toReal_mono (finite hy hx _)
    (T.w895721 Y (cut_anti (T.w455080 _ hy) X h))

theorem initial (hy : Y ∈ T.L Unit) (le : X ≤ Y) : value T Y X 0 = 0 := by
  rw [value, profile, PartitionTransport.cut,w033000 (T.w455080 _ hy),
    sup_eq_right.mpr le,T.w616425,ENNReal.toReal_zero]

theorem ceiling (hy : Y ∈ T.L Unit) (hx : X ∈ T.L Unit) (le : X ≤ Y) {t : ℝ} (ht : 0 ≤ t) :
    value T Y X t ≤ t := by
  have b := window_bound hy hx 0 ht
  rw [window,zero_add,show PartitionTransport.cut T Y X 0 = Y by
    rw [PartitionTransport.cut,w033000 (T.w455080 _ hy), sup_eq_right.mpr le]] at b
  simpa only [value,profile,Fintype.card_unit,Nat.cast_one,mul_one,
    ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top b

theorem slope (hy : Y ∈ T.L Unit) (hx : X ∈ T.L Unit) (le : X ≤ Y) {s : ℝ} (hs : 0 ≤ s) :
    value T Y X (s+1) - value T Y X s = (window T Y X s 1).toReal := by
  have fin : window T Y X s 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (window_bound hy hx s zero_le_one)
  rw [value,value,increments (T.w455080 _ hy) le hs zero_le_one,
    ENNReal.toReal_add (finite hy hx s) fin,add_sub_cancel_left]

theorem extrapolate (hy : Y ∈ T.L Unit) (hx : X ∈ T.L Unit) (le : X ≤ Y)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    value T Y X (t+m) ≤ value T Y X t + m * (value T Y X (t+1) - value T Y X t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have fin : window T Y X t 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (window_bound hy hx t zero_le_one)
    have a := decreasing (T.w455080 _ hy) (T.w455080 _ hx) zero_le_one
      (show t ≤ t+(m:ℝ) by simp)
    have b := ENNReal.toReal_mono fin a
    rw [Nat.cast_succ, ← add_assoc]
    linarith only [ih,b,slope hy hx le ht,slope hy hx le (show 0 ≤ t+(m:ℝ) by positivity)]
end Real

variable {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)
  {x y z u : Mark} {s : ℝ}

theorem upper_mem (h : Tripod Z x y z u s) : upper D x y z ∈ D.R.T.L Unit :=
  top_mem (D.R.w213857 h.ax) (D.R.w213857 h.ay) (D.R.w213857 h.az)
theorem lower_mem (h : Tripod Z x y z u s) : lower D x y z ∈ D.R.T.L Unit :=
  base_mem (D.R.w213857 h.ax) (D.R.w213857 h.ay) (D.R.w213857 h.az)

theorem ordered (h : Tripod Z x y z u s) : Monotone (readout D x y z) :=
  monotone (upper_mem D h) (lower_mem D h)

theorem steps {H : ℕ} (hH : 0 < H) (h : Tripod Z x y z u (125*H)) {t : ℝ}
    (ht : 0 ≤ t) (lt : t ≤ H) :
    readout D x y z t + 1/200 ≤ readout D x y z (t+1) := by
  have hy := upper_mem D h
  have hx := lower_mem D h
  have le : lower D x y z ≤ upper D x y z := inside
  have b : readout D x y z t ≤ t := ceiling hy hx le ht
  have e : readout D x y z (t + ↑(2500*H)) ≤ readout D x y z t +
      (↑(2500*H) : ℝ) * (readout D x y z (t+1) - readout D x y z t) :=
    extrapolate hy hx le ht (2500*H)
  push_cast at e
  have l := (captured D h).trans (ordered D h (show 20*(125*(H:ℝ)) ≤ t + 2500*H by linarith))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < H by positivity)
  linarith only [l,b,lt,e]

theorem coin_steps (H : ℕ) (hH : 0 < H) {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ H) :
    let r := rescale (1/20) (125*H)
    readout D (r coinX) (r coinY) (r coinZ) t + 1/200 ≤
      readout D (r coinX) (r coinY) (r coinZ) (t+1) :=
  steps D hH (resize (coins Z) (show (0:ℝ) < 125*H by positivity)) ht lt

/-- Apply the existing graph-transfer operation to the upper lattice. -/
def probe (x y z : Mark) (a b : ℤ) : ℝ :=
  size D (row (upper D x y z)) (transfer (horizon D) (direction D a) (direction D b)
    (row (lower D x y z)) (col (upper D x y z)))

theorem probe_eq (h : Tripod Z x y z u s) {a b : ℤ} (ne : a ≠ b) :
    probe D x y z a b = readout D x y z ((b-a).natAbs.factorization p.val) := by
  have eq : Matrix.of (fun (_ : Unit) (_ : Unit) => b-a) =
      (b-a) • (1 : Matrix Unit Unit ℤ) := by ext i j; cases i; cases j; simp
  have v : padicValInt p.val (b-a) = (b-a).natAbs.factorization p.val := by
    simp [padicValInt,Nat.factorization_def _ p.2]
  rw [probe, size,horizon,direction,direction,transfer_eq,horizontal,
    imageJoin,times,v345744,eq,D.w391798 p.2 _ (D.R.T.w455080 _ (upper_mem D h)) _
      (sub_ne_zero.mpr (Ne.symm ne)), v]
  rfl

theorem separate {a b : ℤ} (ne : a ≠ b) :
    (¬ p.val ∣ (b-a).natAbs → probe D coinX coinY coinZ a b = 0) ∧
    (p.val ∣ (b-a).natAbs → 27/5000 ≤ probe D coinX coinY coinZ a b) := by
  rw [probe_eq D (coins Z) ne]
  constructor
  · intro h
    rw [Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero]
    exact initial (upper_mem D (coins Z)) (show lower D coinX coinY coinZ ≤
      upper D coinX coinY coinZ from inside)
  · intro h
    have ge := p.2.factorization_pos_of_dvd (by omega : (b-a).natAbs ≠ 0) h
    exact (first D).trans (ordered D (coins Z) (by exact_mod_cast ge))

#print axioms PartitionTransport.Button.extrapolate
#print axioms PartitionTransport.Button.steps
#print axioms PartitionTransport.Button.coin_steps
#print axioms PartitionTransport.Button.probe_eq
#print axioms PartitionTransport.Button.separate
end PartitionTransport.Button
