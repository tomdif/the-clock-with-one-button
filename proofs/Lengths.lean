import Separation

/-! The least asymptotic cost of fine chains is a distance observation
available on any metric space. On every warped example it recovers arc length. -/
noncomputable section
open Set Metric CircleIntegerGeometry Finset
namespace Motion

variable {X : Type*} [MetricSpace X]

def Fine (p : ℕ → X) (n : ℕ) (δ : ℝ) := ∀ i < n, dist (p i) (p (i+1)) ≤ δ

def cost (p : ℕ → X) (n : ℕ) := ∑ i ∈ range n, dist (p i) (p (i+1))

def LengthReading (x y : X) (r : ℝ) : Prop :=
  (∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (p : ℕ → X),
    p 0 = x ∧ p n = y ∧ Fine p n δ ∧ cost p n ≤ r) ∧
  ∀ s : ℝ, s < r → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (p : ℕ → X),
    p 0 = x → p n = y → Fine p n δ → s ≤ cost p n

theorem reading_unique {x y : X} {r t : ℝ} (hr : LengthReading x y r)
    (ht : LengthReading x y t) : r = t := by
  have one {s u : ℝ} (l : LengthReading x y s) (h : LengthReading x y u) : u ≤ s := by
    by_contra! ne
    obtain ⟨δ,pos,all⟩ := h.2 ((s+u)/2) (by linarith)
    obtain ⟨n,p,a,b,small,low⟩ := l.1 δ pos
    linarith [all n p a b small]
  exact le_antisymm (one ht hr) (one hr ht)

variable (c : Parameter)

theorem small_steps_lower {p : ℕ → Warped c} {n : ℕ} {δ : ℝ} (small : Fine p n δ) :
    (1-c.val*δ)*dist (p 0).pt (p n).pt ≤ cost p n := by
  by_cases h : 0 ≤ 1-c.val*δ
  · apply le_trans (mul_le_mul_of_nonneg_left
      (dist_le_range_sum_dist (fun i => (p i).pt) n) h)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    let t := dist (p i).pt (p (i+1)).pt
    have l : 0 ≤ t := dist_nonneg
    have e : squash c t ≤ δ := small i (mem_range.mp hi)
    have eq : squash c t * (1+c.val*t) = t := div_mul_cancel₀ _ (denom c l).ne'
    change (1-c.val*δ)*t ≤ squash c t
    linarith [mul_le_mul_of_nonneg_right e (mul_nonneg c.property l)]
  apply le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) dist_nonneg)
  exact sum_nonneg (fun _ _ => dist_nonneg)

theorem warped_length (x y : Warped c) : LengthReading x y (dist x.pt y.pt) := by
  let D := dist x.pt y.pt
  have hd : 0 ≤ D := dist_nonneg
  constructor
  · intro δ hδ
    obtain ⟨k,large⟩ := exists_nat_gt (D/δ)
    have pos : (0:ℝ) < k := (div_nonneg hd hδ.le).trans_lt large
    have tiny : D/k < δ := by
      rw [div_lt_iff₀ pos]
      linarith [(div_lt_iff₀ hδ).mp large]
    obtain ⟨f,leg⟩ := circle_travel x.pt y.pt
    let p : ℕ → Warped c := fun i => ⟨f (i*(D/k))⟩
    have mem (i : ℕ) (hi : i ≤ k) : (i:ℝ)*(D/k) ∈ Icc 0 D := by
      have h : (i:ℝ) ≤ k := by exact_mod_cast hi
      exact ⟨by positivity,(mul_le_mul_of_nonneg_right h (div_nonneg hd pos.le)).trans_eq
        (mul_div_cancel₀ _ pos.ne')⟩
    have bound (i : ℕ) (hi : i < k) : dist (p i) (p (i+1)) ≤ D/k := by
      change squash c (dist (f (i*(D/k))) (f ((↑(i+1 : ℕ))*(D/k)))) ≤ _
      rw [leg.exactDist _ (mem i hi.le) _ (mem (i+1) hi),Nat.cast_succ,
        show (i:ℝ)*(D/k)-(i+1)*(D/k) = -(D/k) by ring,abs_neg,
        abs_of_nonneg (div_nonneg hd pos.le)]
      exact div_le_self (div_nonneg hd pos.le)
        (le_add_of_nonneg_right (mul_nonneg c.property (div_nonneg hd pos.le)))
    refine ⟨k,p,?_,?_,fun i hi => (bound i hi).trans tiny.le,?_⟩
    · simp [p,leg.start]
    · simp [p,mul_div_cancel₀ _ pos.ne',D,leg.finish]
    apply le_trans (sum_le_sum (fun i hi => bound i (mem_range.mp hi)))
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne']
  intro s hs
  change s < D at hs
  have pc := c.property
  let δ := (D-s)/(1+c.val*D)
  have pos : 0 < δ := div_pos (sub_pos.mpr hs) (by positivity)
  have eq : δ * (1+c.val*D) = D-s := div_mul_cancel₀ _ (by positivity : 1+c.val*D ≠ 0)
  refine ⟨δ,pos,fun n p hx hy small => ?_⟩
  have low := small_steps_lower c small
  rw [hx,hy] at low
  change (1-c.val*δ)*D ≤ _ at low
  linarith

#print axioms reading_unique
#print axioms small_steps_lower
#print axioms warped_length
end Motion
