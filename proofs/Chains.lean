import Local

/-! A finite chain that visits N possible states can be shortened to at most N steps.
The resulting approximate paths need no interpolation in the ambient space. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

def Chain (V : Finset X) (P : X → Prop) (δ : ℝ) (n : ℕ) (x : X) :=
  ∃ p : ℕ → X, P (p 0) ∧ p n = x ∧ (∀ i, p i ∈ V) ∧ ∀ i, dist (p i) (p (i+1)) ≤ δ

variable {V : Finset X} {P : X → Prop} {δ : ℝ} {x y : X} {n : ℕ}

lemma Chain.mem (h : Chain V P δ n x) : x ∈ V := by
  obtain ⟨p,_,rfl,m,_⟩ := h
  exact m n

lemma Chain.start (hd : 0 ≤ δ) (m : x ∈ V) (b : P x) : Chain V P δ n x :=
  ⟨fun _ => x,b,rfl,fun _ => m,fun _ => by simpa using hd⟩

lemma Chain.extend (h : Chain V P δ n x) (hd : 0 ≤ δ)
    (m : y ∈ V) (e : dist x y ≤ δ) : Chain V P δ (n+1) y := by
  obtain ⟨p,b,rfl,k,d⟩ := h
  refine ⟨fun i => if i ≤ n then p i else y, by simpa using b, by simp, ?_,?_⟩
  · intro i
    dsimp only
    split
    · exact k _
    exact m
  intro i
  dsimp only
  by_cases hi : i < n
  · rw [ite_eq_left hi.le,ite_eq_left (show i+1 ≤ n by omega)]
    exact d i
  by_cases he : i = n
  · subst i
    simpa using e
  rw [ite_eq_right (show ¬ i ≤ n by omega),ite_eq_right (show ¬ i+1 ≤ n by omega),dist_self]
  exact hd

/-- A bounded-length reachability test becomes locally constant on the sample. -/
theorem stable_index (V : Finset X) (P : X → Prop) (hd : 0 ≤ δ) :
    ∃ n ≤ V.card, ∀ x, Chain V P δ (n+1) x → Chain V P δ n x := by
  classical
  by_contra! changeAt
  let R := fun n => V.filter (Chain V P δ n)
  have bound (n : ℕ) (hn : n ≤ V.card+1) : n ≤ (R n).card := by
    induction n with
    | zero => omega
    | succ i ih =>
      obtain ⟨x,haveX,no⟩ := changeAt i (by omega)
      have sub : R i ⊂ R (i+1) := by
        constructor
        · intro y hy
          obtain ⟨m,h⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨m,h.extend hd m (by simpa using hd)⟩
        intro le
        exact no (Finset.mem_filter.mp (le (Finset.mem_filter.mpr ⟨haveX.mem,haveX⟩))).2
      exact lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card sub)
  exact Nat.not_succ_le_self _ ((bound _ le_rfl).trans (Finset.card_filter_le _ _))

lemma chain_span (p : ℕ → X) (steps : ∀ i, dist (p i) (p (i+1)) ≤ δ)
    (i j : ℕ) (h : i ≤ j) : dist (p i) (p j) ≤ ((j:ℝ)-i)*δ := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [Nat.cast_succ]
    linarith [steps j, dist_triangle (p i) (p j) (p (j+1))]

/-- Read a chain at real times. The additive error is one mesh step. -/
theorem chain_approx (hd : 0 ≤ δ) (n : ℕ) (p : ℕ → X)
    (steps : ∀ i, dist (p i) (p (i+1)) ≤ δ) :
    ∃ f : ℝ → X, f 0 = p 0 ∧ f 1 = p n ∧ (∀ t, ∃ i, f t = p i) ∧
      ∀ s t : ℝ, dist (f s) (f t) ≤ (n:ℝ)*δ*|s-t|+δ := by
  let k := fun t : ℝ => ⌊(n:ℝ) * max t 0⌋₊
  refine ⟨fun t => p (k t), by simp [k], by simp [k], fun t => ⟨_,rfl⟩,?_⟩
  have one (s t : ℝ) (le : s ≤ t) : dist (p (k s)) (p (k t)) ≤ (n:ℝ)*δ*|s-t|+δ := by
    have a : ((k s):ℝ) ≤ (n:ℝ)*max s 0 := Nat.floor_le (by positivity)
    have b : ((k t):ℝ) ≤ (n:ℝ)*max t 0 := Nat.floor_le (by positivity)
    have c : (n:ℝ)*max s 0 < (k s:ℝ) + 1 := Nat.lt_floor_add_one _
    have d : max t 0 - max s 0 ≤ t - s := by
      rcases le_total t 0 with l|l
      · rw [max_eq_right l,max_eq_right (le.trans l)]
        linarith
      rw [max_eq_left l]
      linarith [le_max_left s 0]
    have e := Nat.floor_mono (mul_le_mul_of_nonneg_left (max_le_max le (le_refl 0))
      (show (0:ℝ) ≤ n by positivity))
    apply (chain_span p steps (k s) (k t) e).trans
    have diff : (k t:ℝ)-(k s:ℝ) ≤ (n:ℝ)*(t-s)+1 := by
      linarith [mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ n by positivity)]
    rw [abs_of_nonpos (by linarith)]
    linarith [mul_le_mul_of_nonneg_right diff hd]
  intro s t
  rcases le_total s t with l|l
  · exact one s t l
  rw [dist_comm,abs_sub_comm]
  exact one t s l

#print axioms stable_index
#print axioms chain_approx
end Motion
