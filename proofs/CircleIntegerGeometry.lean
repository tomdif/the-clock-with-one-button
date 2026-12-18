import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Geometric Derivation of Every Integer from the Circle `S¹ = ℝ / ℤ`

This module is **100% pure Mathlib and completely unconditional** (zero external axioms,
zero `v827334` / `v746865` hypotheses). Starting **only** from the compact metric circle group
`S1 := AddCircle (1 : ℝ)`, it derives every integer `a ∈ ℤ` together with its entire
additive, multiplicative, prime-adic, Witt-Frobenius, and archimedean geometry:

1. **Deriving `(ℤ, +, ×)` as Continuous Circle Symmetries (`circleEnd_ringEquiv_int`):**
   - `CircleEnd` is the ring of continuous additive endomorphisms `φ : S1 → S1`
     (addition = fiberwise circle sum, multiplication = composition, negation = reflection).
   - Every continuous circle endomorphism is uniquely `x ↦ a • x` for a unique `a ∈ ℤ`,
     giving a canonical ring isomorphism `CircleEnd ≃+* ℤ` (and intrinsic commutativity!).
   - **Profinite vs. Integer Boundary (`torsionEnd_continuous_iff_int`, `primeProj_discontinuous`):**
     On the dense torsion skeleton `TorsionCircle = ℚ/ℤ ⊂ S1`, arbitrary profinite
     endomorphisms (like the prime-`p` idempotent `primeProj p` acting as `1` on `S¹[p^∞]`
     and `0` on all `S¹[q^∞]`) exist algebraically, yet **tear the circle apart**
     (`1/(p(p^k+1)) = 1/p - p^(k-1)/(p^k+1)`). Continuity in the circle metric cuts
     `End(ℚ/ℤ) ≅ ℤ̂` down to **exact** `ℤ`.
2. **Deriving Archimedean Size `|a|` as Metric Stretching & Fiber Cardinality:**
   - `circleEnd_lipschitz_exact`: `|a|` is the **exact minimal Lipschitz constant** of `φ_a` on `S1`.
   - `circleEnd_ker_card`: for `a ≠ 0`, `ker φ_a ≃+ ZMod |a|` is a finite regular `|a|`-gon.
3. **Deriving Primes, Prime Factorization & `p`-adic Valuations on `S1`:**
   - `prime_iff_simple_circle_kernel`: `m ≥ 2` is **prime** iff `ker φ_m` is a **simple**
     (minimal nontrivial) finite subgroup of `S1`.
   - `circleEnd_p_kernel_valuation`: `p^k ∣ a` iff `φ_a` collapses the `k`-th `p`-torsion shell
     `S¹[p^k]`, `ker φ_a ∩ S¹[p^∞] = S¹[p^{v_p(a)}]` has exact order `p^{v_p(a)}`, `φ_a` is
     an automorphism of `S¹[p^∞]` iff `p ∤ a`, and the Fundamental Theorem of Arithmetic is the
     primary decomposition `|ker φ_a| = ∏_p |ker φ_a ∩ S¹[p^∞]|`.
4. **Deriving the Big Witt Teichmüller Vector `[a]`, Periodic Orbits & `p`-Derivations `δ_p(a)`:**
   - `circleEnd_lefschetz_eq_teich`: for **every** `a ∈ ℤ` (positive, zero, and negative!) and
     every `n ≥ 1`, the signed Lefschetz index `L(φ_a^n) = 1 - a^n`, so `1 - L(φ_a^n) = a^n = [a](n)`.
   - `circleEnd_primPer_orbits`: for every `a ≥ 2` and every `d ≥ 2`, the primitive period-`d`
     points of `φ_a` on `S1` partition into free `d`-cycles whose exact orbit count is the
     Big Witt necklace coordinate `M_d([a]) = (1/d) ∑_{xy=d} μ(x) a^y`.
   - `circleEnd_prime_orbits_eq_delta`: for every prime `p`, the exact number of primitive
     period-`p` orbits of `φ_a` on `S1` is **`-δ_p(a) = (a^p - a)/p`** (for `a ≥ 2`) and
     **`+δ_p(a) = (a - a^p)/p`** (for `a ≤ -2` and odd `p`).
   - `p ∣ |period-p orbits| ↔ p ∣ δ_p(a)` (`p^2 ∣ a` when `p ∣ a`; Wieferich when `p ∤ a`).
5. **Deriving Addition vs. Multiplication via Crossing Loops on Wedged Roses `R_a ∨ R_b`:**
   - `crossingLoops_card`: `|CrossLoops a b n| = (a + b)^n - a^n - b^n`.
   - `crossingLoops_exact_orbits`: `0` crossing loops of length `1`, `ab` orbits of length `2`,
     `ab(a+b)` orbits of length `3`, and `δ_p(a) + δ_p(b) - δ_p(a+b)` orbits of every prime length `p`.
   - `catalan_circle_geometry`: concrete verified witness on `2^3 + 1 = 3^2` (`8 + 1 = 9`).
-/

noncomputable section

open ArithmeticFunction

namespace CircleIntegerGeometry

private local instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-! ### Ambient Geometric Object: The Unit Circle `S1 = ℝ / ℤ` -/

/-- The unit circle `S¹ = ℝ / ℤ` with its canonical geodesic arc-length metric and rotation group law. -/
abbrev S1 := AddCircle (1 : ℝ)

/-- Canonical covering projection `π : ℝ →+ S¹`. -/
def circleMk : ℝ →+ S1 := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

lemma circleMk_eq_coe (x : ℝ) : circleMk x = (x : S1) := rfl

lemma circleMk_eq_zero_iff (x : ℝ) : circleMk x = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [circleMk_eq_coe, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

lemma circleMk_eq_iff (x y : ℝ) : circleMk x = circleMk y ↔ ∃ k : ℤ, (k : ℝ) = x - y := by
  rw [← sub_eq_zero, ← map_sub, circleMk_eq_zero_iff]

lemma circleMk_intCast (k : ℤ) : circleMk (k : ℝ) = 0 :=
  (circleMk_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩

lemma circleMk_natCast (n : ℕ) : circleMk (n : ℝ) = 0 :=
  (circleMk_eq_zero_iff (n : ℝ)).mpr ⟨(n : ℤ), by push_cast; rfl⟩

lemma circleMk_one : circleMk (1 : ℝ) = 0 := by
  simpa using circleMk_natCast 1

lemma circleMk_norm_eq_abs {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖circleMk x‖ = |x| := by
  rw [circleMk_eq_coe]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx)

lemma circleMk_norm_le_abs (x : ℝ) : ‖circleMk x‖ ≤ |x| := by
  rw [circleMk_eq_coe]
  have h1 := AddCircle.norm_eq (1 : ℝ) (x := x)
  rw [inv_one, one_mul, mul_one] at h1
  rw [h1]
  have hround := abs_sub_round x
  by_cases hx : |x| ≤ 1 / 2
  · have h2 := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hx)
    rw [h1] at h2; exact h2.le
  · push Not at hx
    exact hround.trans hx.le

lemma circleMk_inj_on_small {r₁ r₂ : ℝ} (h1 : |r₁| < 1 / 2) (h2 : |r₂| < 1 / 2)
    (heq : circleMk r₁ = circleMk r₂) : r₁ = r₂ := by
  obtain ⟨k, hk⟩ := (circleMk_eq_iff r₁ r₂).mp heq
  have habs : |(k : ℝ)| < 1 := by
    rw [hk]
    calc |r₁ - r₂| ≤ |r₁| + |r₂| := abs_sub r₁ r₂
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hk0 : k = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    linarith
  rw [hk0, Int.cast_zero] at hk
  linarith

lemma exists_small_lift {y : S1} (hy : ‖y‖ < 1 / 4) :
    ∃ r : ℝ, |r| < 1 / 4 ∧ circleMk r = y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨x - (round x : ℝ), ?_, ?_⟩
  · have hnorm := AddCircle.norm_eq (1 : ℝ) (x := x)
    rw [inv_one, one_mul, mul_one] at hnorm
    rwa [← hnorm]
  · rw [map_sub, circleMk_intCast, sub_zero]; rfl

lemma norm_zsmul_le_circle (a : ℤ) (z : S1) : ‖a • z‖ ≤ (a.natAbs : ℝ) * ‖z‖ := by
  have hnat : ∀ n : ℕ, ‖n • z‖ ≤ (n : ℝ) * ‖z‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add ih le_rfl)
  rcases Int.natAbs_eq a with h | h
  · conv_lhs => rw [h]
    rw [natCast_zsmul]
    exact hnat a.natAbs
  · have hneg : a = -(a.natAbs : ℤ) := by omega
    conv_lhs => rw [hneg]
    rw [neg_zsmul, norm_neg, natCast_zsmul]
    exact hnat a.natAbs

/-! ### Part 1: Deriving `(ℤ, +, ×)` as Continuous Circle Endomorphisms -/

/-- A continuous group endomorphism of the circle `S¹`. -/
@[ext]
structure CircleEnd where
  hom : S1 →ₜ+ S1

namespace CircleEnd

instance : CoeFun CircleEnd (fun _ => S1 → S1) := ⟨fun φ => φ.hom⟩

lemma map_add (φ : CircleEnd) (x y : S1) : φ (x + y) = φ x + φ y := φ.hom.map_add x y
lemma map_zero (φ : CircleEnd) : φ 0 = 0 := φ.hom.map_zero
lemma map_neg (φ : CircleEnd) (x : S1) : φ (-x) = -φ x := φ.hom.map_neg x
lemma map_sub (φ : CircleEnd) (x y : S1) : φ (x - y) = φ x - φ y := φ.hom.map_sub x y
lemma map_nsmul (φ : CircleEnd) (n : ℕ) (x : S1) : φ (n • x) = n • φ x :=
  _root_.map_nsmul φ.hom.toAddMonoidHom n x
lemma map_zsmul (φ : CircleEnd) (k : ℤ) (x : S1) : φ (k • x) = k • φ x :=
  _root_.map_zsmul φ.hom.toAddMonoidHom k x
lemma continuous (φ : CircleEnd) : Continuous φ := φ.hom.continuous

/-- Pointwise sum, negation, composition multiplication, zero, and identity make `CircleEnd` a ring. -/
instance : Zero CircleEnd := ⟨⟨0⟩⟩
instance : One CircleEnd := ⟨⟨ContinuousAddMonoidHom.id S1⟩⟩
instance : Add CircleEnd := ⟨fun φ ψ => ⟨φ.hom + ψ.hom⟩⟩
instance : Neg CircleEnd := ⟨fun φ => ⟨-φ.hom⟩⟩
instance : Sub CircleEnd := ⟨fun φ ψ => ⟨φ.hom - ψ.hom⟩⟩
instance : Mul CircleEnd := ⟨fun φ ψ => ⟨φ.hom.comp ψ.hom⟩⟩

@[simp] lemma zero_apply (x : S1) : (0 : CircleEnd) x = 0 := rfl
@[simp] lemma one_apply (x : S1) : (1 : CircleEnd) x = x := rfl
@[simp] lemma add_apply (φ ψ : CircleEnd) (x : S1) : (φ + ψ) x = φ x + ψ x := rfl
@[simp] lemma neg_apply (φ : CircleEnd) (x : S1) : (-φ) x = -(φ x) := rfl
@[simp] lemma sub_apply (φ ψ : CircleEnd) (x : S1) : (φ - ψ) x = φ x - ψ x := rfl
@[simp] lemma mul_apply (φ ψ : CircleEnd) (x : S1) : (φ * ψ) x = φ (ψ x) := rfl

lemma ext_fun {φ ψ : CircleEnd} (h : ∀ x : S1, φ x = ψ x) : φ = ψ := by
  cases φ; cases ψ; congr; ext x; exact h x

instance : Ring CircleEnd where
  add := (· + ·)
  add_assoc _ _ _ := ext_fun fun _ => _root_.add_assoc _ _ _
  zero := 0
  zero_add _ := ext_fun fun _ => _root_.zero_add _
  add_zero _ := ext_fun fun _ => _root_.add_zero _
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := ext_fun fun _ => _root_.sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel _ := ext_fun fun _ => _root_.neg_add_cancel _
  add_comm _ _ := ext_fun fun _ => _root_.add_comm _ _
  mul := (· * ·)
  left_distrib φ ψ χ := ext_fun fun x => φ.map_add (ψ x) (χ x)
  right_distrib _ _ _ := ext_fun fun _ => rfl
  zero_mul _ := ext_fun fun _ => rfl
  mul_zero φ := ext_fun fun _ => φ.map_zero
  mul_assoc _ _ _ := ext_fun fun _ => rfl
  one := 1
  one_mul _ := ext_fun fun _ => rfl
  mul_one _ := ext_fun fun _ => rfl

end CircleEnd

/-- The continuous circle endomorphism `φ_a(x) = a • x` associated to an integer `a ∈ ℤ`. -/
def endOfInt (a : ℤ) : CircleEnd where
  hom :=
    { toFun := fun x => a • x
      map_zero' := zsmul_zero a
      map_add' := fun x y => smul_add a x y
      continuous_toFun := by
        refine Metric.continuous_iff.mpr fun x ε hε => ?_
        refine ⟨ε / ((a.natAbs : ℝ) + 1), div_pos hε (by positivity), fun y hy => ?_⟩
        rw [dist_eq_norm] at hy ⊢
        rw [← smul_sub]
        have hle := norm_zsmul_le_circle a (y - x)
        have hlt : (a.natAbs : ℝ) * ‖y - x‖ < ((a.natAbs : ℝ) + 1) * (ε / ((a.natAbs : ℝ) + 1)) := by
          have h1 : (a.natAbs : ℝ) * ‖y - x‖ ≤ ((a.natAbs : ℝ) + 1) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          have h2 : ((a.natAbs : ℝ) + 1) * ‖y - x‖ < ((a.natAbs : ℝ) + 1) * (ε / ((a.natAbs : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
          exact lt_of_le_of_lt h1 h2
        rw [mul_div_cancel₀ _ (by positivity)] at hlt
        exact lt_of_le_of_lt hle hlt }

@[simp] lemma endOfInt_apply (a : ℤ) (x : S1) : endOfInt a x = a • x := rfl

lemma endOfInt_zero : endOfInt 0 = 0 := CircleEnd.ext_fun fun _ => zero_zsmul _
lemma endOfInt_one : endOfInt 1 = 1 := CircleEnd.ext_fun fun _ => one_zsmul _
lemma endOfInt_add (a b : ℤ) : endOfInt (a + b) = endOfInt a + endOfInt b :=
  CircleEnd.ext_fun fun x => add_smul a b x
lemma endOfInt_mul (a b : ℤ) : endOfInt (a * b) = endOfInt a * endOfInt b :=
  CircleEnd.ext_fun fun x => mul_smul a b x

lemma endOfInt_injective : Function.Injective endOfInt := by
  intro a b hab
  have hsub : endOfInt (a - b) = 0 := by
    apply CircleEnd.ext_fun; intro x
    have hx := congrArg (fun φ : CircleEnd => φ x) hab
    rw [endOfInt_apply, sub_smul, CircleEnd.zero_apply, sub_eq_zero]
    exact hx
  by_contra hne
  set d := (a - b).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hx := congrArg (fun φ : CircleEnd => φ (circleMk (1 / (2 * (d : ℝ))))) hsub
  simp only [endOfInt_apply, CircleEnd.zero_apply] at hx
  have hsmul : (a - b) • circleMk (1 / (2 * (d : ℝ))) = circleMk (((a - b : ℤ) : ℝ) / (2 * (d : ℝ))) := by
    rw [← map_zsmul, zsmul_eq_mul]; ring_nf
  rw [hsmul] at hx
  have habs_int : |((a - b : ℤ) : ℝ)| = (d : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs : |((a - b : ℤ) : ℝ) / (2 * (d : ℝ))| = 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ)), habs_int]
    field_simp
  have hnorm : ‖circleMk (((a - b : ℤ) : ℝ) / (2 * (d : ℝ)))‖ = 1 / 2 := by
    rw [circleMk_norm_eq_abs (by linarith), habs]
  rw [hx, norm_zero] at hnorm
  norm_num at hnorm

/-- The dense torsion skeleton `TorsionCircle = ℚ/ℤ ⊂ S¹` of all roots of unity. -/
def TorsionCircle : AddSubgroup S1 where
  carrier := {x : S1 | ∃ n : ℕ, 0 < n ∧ n • x = 0}
  zero_mem' := ⟨1, Nat.one_pos, nsmul_zero 1⟩
  add_mem' := by
    rintro x y ⟨m, hm, hmx⟩ ⟨n, hn, hny⟩
    refine ⟨m * n, mul_pos hm hn, ?_⟩
    have h1 : (m * n) • x = 0 := by rw [mul_comm, mul_smul, hmx, smul_zero]
    have h2 : (m * n) • y = 0 := by rw [mul_smul, hny, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  neg_mem' := by
    rintro x ⟨n, hn, hnx⟩
    exact ⟨n, hn, by rw [smul_neg, hnx, neg_zero]⟩

lemma circleMk_rat_mem_torsion (k : ℤ) {n : ℕ} (hn : 0 < n) :
    circleMk ((k : ℝ) / (n : ℝ)) ∈ TorsionCircle := by
  refine ⟨n, hn, ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact circleMk_intCast k

/-- Core dyadic-bisection rigidity lemma: any additive map `f : TorsionCircle →+ S¹` that is
continuous at `0` in the circle metric MUST coincide with `x ↦ a • x` for a unique integer `a ∈ ℤ`. -/
private lemma torsion_continuous_at_zero_eq_zsmul (f : TorsionCircle →+ S1)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : TorsionCircle, ‖(x : S1)‖ < δ → ‖f x‖ < ε) :
    ∃ a : ℤ, ∀ x : TorsionCircle, f x = a • (x : S1) := by
  obtain ⟨δ, hδ, hsmall⟩ := hcont (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 : ℝ) (1 / δ))
  have hN4 : (4 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNδ : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have h1N_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hδ).mp hNδ
    linarith
  let unitElem : ℕ → TorsionCircle := fun m =>
    ⟨circleMk (1 / ((2 ^ m * N : ℕ) : ℝ)), by
      simpa using circleMk_rat_mem_torsion 1 (mul_pos (pow_pos (by norm_num : 0 < 2) m) hNpos)⟩
  have hunit_norm : ∀ m : ℕ, ‖(unitElem m : S1)‖ < δ := fun m => by
    have hpos : (0 : ℝ) < ((2 ^ m * N : ℕ) : ℝ) := Nat.cast_pos.mpr (mul_pos (pow_pos (by norm_num) m) hNpos)
    have hle : 1 / ((2 ^ m * N : ℕ) : ℝ) ≤ 1 / (N : ℝ) := by
      apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hNpos)
      have h1 : N ≤ 2 ^ m * N := Nat.le_mul_of_pos_left N (pow_pos (by norm_num) m)
      exact_mod_cast h1
    have h1 : ‖(unitElem m : S1)‖ ≤ |1 / ((2 ^ m * N : ℕ) : ℝ)| := circleMk_norm_le_abs _
    rw [abs_of_pos (one_div_pos.mpr hpos)] at h1
    exact lt_of_le_of_lt (h1.trans hle) h1N_lt
  obtain ⟨r0, hr0_abs, hr0_eq⟩ := exists_small_lift (hsmall (unitElem 0) (hunit_norm 0))
  have hNr0 : circleMk ((N : ℝ) * r0) = 0 := by
    have h1 : N • (unitElem 0) = 0 := by
      apply Subtype.ext
      change N • circleMk (1 / ((2 ^ 0 * N : ℕ) : ℝ)) = 0
      rw [pow_zero, one_mul, ← map_nsmul, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hNpos.ne')]
      exact circleMk_one
    have h2 : N • f (unitElem 0) = 0 := by rw [← map_nsmul, h1, _root_.map_zero]
    rw [← hr0_eq, ← map_nsmul, nsmul_eq_mul] at h2
    exact h2
  obtain ⟨a, ha⟩ := (circleMk_eq_zero_iff _).mp hNr0
  have hr0_val : r0 = (a : ℝ) / (N : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hNpos.ne'), mul_comm]; exact ha.symm
  have hdyadic : ∀ m : ℕ, f (unitElem m) = circleMk ((a : ℝ) / ((2 ^ m * N : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, one_mul, ← hr0_val, hr0_eq]
    | succ m ih =>
      obtain ⟨r, hr_abs, hr_eq⟩ := exists_small_lift (hsmall (unitElem (m + 1)) (hunit_norm (m + 1)))
      have h2unit : (2 : ℕ) • unitElem (m + 1) = unitElem m := by
        apply Subtype.ext
        change (2 : ℕ) • circleMk (1 / ((2 ^ (m + 1) * N : ℕ) : ℝ)) =
          circleMk (1 / ((2 ^ m * N : ℕ) : ℝ))
        rw [← map_nsmul, nsmul_eq_mul]
        congr 1
        push_cast [pow_succ]
        field_simp
      have h2f : circleMk (2 * r) = circleMk ((a : ℝ) / ((2 ^ m * N : ℕ) : ℝ)) := by
        calc circleMk (2 * r) = (2 : ℕ) • circleMk r := by rw [← map_nsmul, nsmul_eq_mul]; norm_num
          _ = (2 : ℕ) • f (unitElem (m + 1)) := by rw [hr_eq]
          _ = f ((2 : ℕ) • unitElem (m + 1)) := (_root_.map_nsmul f 2 _).symm
          _ = f (unitElem m) := by rw [h2unit]
          _ = circleMk ((a : ℝ) / ((2 ^ m * N : ℕ) : ℝ)) := ih
      have h2r_small : |2 * r| < 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have ha_small : |(a : ℝ) / ((2 ^ m * N : ℕ) : ℝ)| < 1 / 2 := by
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hEq : (a : ℝ) / ((2 ^ m * N : ℕ) : ℝ) = r0 / (2 : ℝ) ^ m := by
          rw [hr0_val]; push_cast; field_simp
        rw [hEq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        have hle : |r0| / (2 : ℝ) ^ m ≤ |r0| := div_le_self (abs_nonneg r0) hpow_ge
        linarith
      have hr_val : 2 * r = (a : ℝ) / ((2 ^ m * N : ℕ) : ℝ) :=
        circleMk_inj_on_small h2r_small ha_small h2f
      rw [← hr_eq]
      congr 1
      have hEq : r = (a : ℝ) / ((2 ^ (m + 1) * N : ℕ) : ℝ) := by
        push_cast [pow_succ] at hr_val ⊢
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hpos : (2 : ℝ) ^ m * (N : ℝ) ≠ 0 := by positivity
        field_simp at hr_val ⊢
        linarith
      exact hEq
  refine ⟨a, fun x => ?_⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x : S1)
  have hdist_zero : ∀ ε : ℝ, 0 < ε → ‖f x - a • (x : S1)‖ < ε := by
    intro ε hε
    obtain ⟨δ', hδ', hsm'⟩ := hcont (ε / 2) (by linarith)
    let η : ℝ := min δ' (ε / (2 * ((a.natAbs : ℝ) + 1)))
    have hη : 0 < η := lt_min hδ' (div_pos hε (by positivity))
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (η * (N : ℝ)))
    have h2m_gt : 1 / (η * (N : ℝ)) < (2 : ℝ) ^ m :=
      lt_of_lt_of_le hm (by exact_mod_cast Nat.lt_two_pow_self.le)
    let D : ℕ := 2 ^ m * N
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (mul_pos (pow_pos (by norm_num) m) hNpos)
    have h1D_lt : 1 / (D : ℝ) < η := by
      rw [div_lt_iff₀ hDpos]
      have h1 := (div_lt_iff₀ (mul_pos hη (Nat.cast_pos.mpr hNpos))).mp h2m_gt
      have hDcast : (D : ℝ) = (2 : ℝ) ^ m * (N : ℝ) := by dsimp [D]; push_cast; rfl
      rw [hDcast]; nlinarith
    let k : ℤ := ⌊t * (D : ℝ)⌋
    let y : TorsionCircle := k • unitElem m
    have hy_val : (y : S1) = circleMk ((k : ℝ) / (D : ℝ)) := by
      change k • circleMk (1 / (D : ℝ)) = circleMk ((k : ℝ) / (D : ℝ))
      rw [← map_zsmul, zsmul_eq_mul, mul_one_div]
    have hfy : f y = a • (y : S1) := by
      rw [map_zsmul, hdyadic m, hy_val, ← map_zsmul, ← map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      congr 1; ring
    have hdiff_small : ‖((x - y : TorsionCircle) : S1)‖ < η := by
      have h1 : ((x - y : TorsionCircle) : S1) = circleMk (t - (k : ℝ) / (D : ℝ)) := by
        rw [AddSubgroup.coe_sub, hy_val, ← ht, map_sub]; rfl
      rw [h1]
      have h2 := circleMk_norm_le_abs (t - (k : ℝ) / (D : ℝ))
      have hfl1 : (k : ℝ) ≤ t * (D : ℝ) := Int.floor_le _
      have hfl2 : t * (D : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : 0 ≤ t - (k : ℝ) / (D : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hDpos]; linarith
      have h4 : t - (k : ℝ) / (D : ℝ) < 1 / (D : ℝ) := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hDpos]; linarith
      rw [abs_of_nonneg h3] at h2
      exact lt_of_le_of_lt h2 (lt_trans h4 h1D_lt)
    have hfx_sub : ‖f (x - y)‖ < ε / 2 :=
      hsm' (x - y) (lt_of_lt_of_le hdiff_small (min_le_left _ _))
    have ha_sub : ‖a • ((x - y : TorsionCircle) : S1)‖ < ε / 2 := by
      have h1 := norm_zsmul_le_circle a ((x - y : TorsionCircle) : S1)
      have h2 : ‖((x - y : TorsionCircle) : S1)‖ < ε / (2 * ((a.natAbs : ℝ) + 1)) :=
        lt_of_lt_of_le hdiff_small (min_le_right _ _)
      have h3 : (a.natAbs : ℝ) * ‖((x - y : TorsionCircle) : S1)‖ <
          ((a.natAbs : ℝ) + 1) * (ε / (2 * ((a.natAbs : ℝ) + 1))) := by
        have hle1 : (a.natAbs : ℝ) * ‖((x - y : TorsionCircle) : S1)‖ ≤
            ((a.natAbs : ℝ) + 1) * ‖((x - y : TorsionCircle) : S1)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        exact lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left h2 (by positivity))
      have h4 : ((a.natAbs : ℝ) + 1) * (ε / (2 * ((a.natAbs : ℝ) + 1))) = ε / 2 := by
        field_simp
      rw [h4] at h3
      exact lt_of_le_of_lt h1 h3
    have hsplit : f x - a • (x : S1) = f (x - y) - a • ((x - y : TorsionCircle) : S1) := by
      rw [map_sub, AddSubgroup.coe_sub, smul_sub, hfy]; abel
    rw [hsplit]
    calc ‖f (x - y) - a • ((x - y : TorsionCircle) : S1)‖
        ≤ ‖f (x - y)‖ + ‖a • ((x - y : TorsionCircle) : S1)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hfx_sub ha_sub
      _ = ε := by ring
  have hnorm0 : ‖f x - a • (x : S1)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖f x - a • (x : S1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (hdist_zero _ hpos)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Theorem 1 — Deriving the Ring of Integers `(ℤ, +, ×)` from the Circle `S¹`:**
The ring `CircleEnd` of continuous group endomorphisms of `S¹ = ℝ/ℤ` (pointwise sum,
composition product) is canonically ring-isomorphic to `ℤ`. In particular, `CircleEnd`
is intrinsically commutative. -/
theorem circleEnd_ringEquiv_int :
    ∃ e : CircleEnd ≃+* ℤ, ∀ a : ℤ, e.symm a = endOfInt a := by
  have hsurj : Function.Surjective endOfInt := by
    intro φ
    have hcont0 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : TorsionCircle, ‖(x : S1)‖ < δ → ‖φ (x : S1)‖ < ε := by
      intro ε hε
      have hc := Metric.continuous_iff.mp φ.continuous 0 ε hε
      rcases hc with ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have h1 := h (x : S1) (by simpa [dist_zero_right] using hx)
      simpa [CircleEnd.map_zero, dist_zero_right] using h1
    obtain ⟨a, ha⟩ := torsion_continuous_at_zero_eq_zsmul
      (φ.hom.toAddMonoidHom.comp TorsionCircle.subtype) hcont0
    refine ⟨a, CircleEnd.ext_fun fun x => ?_⟩
    have hdense : Dense (TorsionCircle : Set S1) := by
      rw [Metric.dense_iff]
      intro y r hr
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      have hn_pos : 0 < n := by
        have : (0 : ℝ) < (n : ℝ) := lt_trans (one_div_pos.mpr hr) hn
        exact_mod_cast this
      let k : ℤ := ⌊t * (n : ℝ)⌋
      refine ⟨circleMk ((k : ℝ) / (n : ℝ)), ?_, circleMk_rat_mem_torsion k hn_pos⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : circleMk ((k : ℝ) / (n : ℝ)) - (t : S1) = circleMk ((k : ℝ) / (n : ℝ) - t) := by
        rw [map_sub]; rfl
      rw [hsub]
      have hle := circleMk_norm_le_abs ((k : ℝ) / (n : ℝ) - t)
      have hfl1 : (k : ℝ) ≤ t * (n : ℝ) := Int.floor_le _
      have hfl2 : t * (n : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hnonpos : (k : ℝ) / (n : ℝ) - t ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hnR]; linarith
      have hgt : t - (k : ℝ) / (n : ℝ) < 1 / (n : ℝ) := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hnR]; linarith
      rw [abs_of_nonpos hnonpos] at hle
      have h1n_lt : 1 / (n : ℝ) < r := by
        rw [div_lt_iff₀ hnR]
        have := (div_lt_iff₀ hr).mp hn
        linarith
      linarith
    have heq : (endOfInt a : S1 → S1) = (φ : S1 → S1) :=
      Continuous.ext_on hdense (endOfInt a).continuous φ.continuous fun y hy =>
        (ha ⟨y, hy⟩).symm
    exact congrFun heq x
  let hom : ℤ →+* CircleEnd :=
    { toFun := endOfInt
      map_one' := endOfInt_one
      map_mul' := endOfInt_mul
      map_zero' := endOfInt_zero
      map_add' := endOfInt_add }
  let eSymm : ℤ ≃+* CircleEnd := RingEquiv.ofBijective hom ⟨endOfInt_injective, hsurj⟩
  exact ⟨eSymm.symm, fun _ => rfl⟩

/-- **Theorem 2 — Continuity at `∞` Cuts Profinite `End(ℚ/ℤ) ≅ ℤ̂` Down to Exact `ℤ`:**
An algebraic endomorphism of the torsion circle `ℚ/ℤ ⊂ S¹` is continuous at `0` in the
circle metric **if and only if** it is multiplication by a unique integer `a ∈ ℤ`. -/
theorem torsionEnd_continuous_iff_int (ψ : TorsionCircle →+ TorsionCircle) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : TorsionCircle, ‖(x : S1)‖ < δ → ‖((ψ x : TorsionCircle) : S1)‖ < ε) ↔
    ∃! a : ℤ, ∀ x : TorsionCircle, ((ψ x : TorsionCircle) : S1) = a • (x : S1) := by
  constructor
  · intro hcont
    obtain ⟨a, ha⟩ := torsion_continuous_at_zero_eq_zsmul (TorsionCircle.subtype.comp ψ) hcont
    refine ⟨a, ha, fun b hb => ?_⟩
    have hdiff : ∀ x : TorsionCircle, (a - b) • (x : S1) = 0 := fun x => by
      rw [sub_smul, sub_eq_zero, ← hb x]
      exact (ha x).symm
    by_contra hne
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    set d := (a - b).natAbs
    have hd : 0 < d := Int.natAbs_pos.mpr hab_ne
    have h2d : 0 < 2 * d := by omega
    let x : TorsionCircle := ⟨circleMk (1 / ((2 * d : ℕ) : ℝ)), by
      simpa using circleMk_rat_mem_torsion 1 h2d⟩
    have hx := hdiff x
    have hsmul : (a - b) • (x : S1) = circleMk (((a - b : ℤ) : ℝ) / (2 * (d : ℝ))) := by
      change (a - b) • circleMk (1 / ((2 * d : ℕ) : ℝ)) = _
      rw [← map_zsmul, zsmul_eq_mul]; push_cast; ring_nf
    rw [hsmul] at hx
    have habs_int : |((a - b : ℤ) : ℝ)| = (d : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have habs : |((a - b : ℤ) : ℝ) / (2 * (d : ℝ))| = 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ)), habs_int]
      field_simp
    have hnorm : ‖circleMk (((a - b : ℤ) : ℝ) / (2 * (d : ℝ)))‖ = 1 / 2 := by
      rw [circleMk_norm_eq_abs (by linarith), habs]
    rw [hx, norm_zero] at hnorm
    norm_num at hnorm
  · rintro ⟨a, ha, -⟩ ε hε
    refine ⟨ε / ((a.natAbs : ℝ) + 1), div_pos hε (by positivity), fun x hx => ?_⟩
    rw [ha x]
    have hle := norm_zsmul_le_circle a (x : S1)
    have hlt : (a.natAbs : ℝ) * ‖(x : S1)‖ < ((a.natAbs : ℝ) + 1) * (ε / ((a.natAbs : ℝ) + 1)) := by
      have h1 : (a.natAbs : ℝ) * ‖(x : S1)‖ ≤ ((a.natAbs : ℝ) + 1) * ‖(x : S1)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hx (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at hlt
    exact lt_of_le_of_lt hle hlt

/-! ### Prime Torsion Circles `S¹[p^∞]` and Explicit Discontinuity of Profinite Idempotents -/

/-- The `p`-torsion circle `S¹[p^∞] = ℚ_p/ℤ_p ⊂ S¹` (all `p`-power roots of unity). -/
def pCircle (p : Nat.Primes) : AddSubgroup S1 where
  carrier := {x : S1 | ∃ k : ℕ, (p.1 ^ k) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have ha : (p.1 ^ (k₁ + k₂)) • x = 0 := by rw [pow_add, mul_comm, mul_smul, h₁, smul_zero]
    have hb : (p.1 ^ (k₁ + k₂)) • y = 0 := by rw [pow_add, mul_smul, h₂, smul_zero]
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- The prime-to-`p` torsion circle `{x ∈ S¹ | ∃ m > 0, ¬ p ∣ m ∧ m • x = 0}`. -/
def pPrimeToCircle (p : Nat.Primes) : AddSubgroup S1 where
  carrier := {x : S1 | ∃ m : ℕ, 0 < m ∧ ¬ p.1 ∣ m ∧ m • x = 0}
  zero_mem' := ⟨1, Nat.one_pos, fun h => p.2.ne_one (Nat.dvd_one.mp h), nsmul_zero 1⟩
  add_mem' := by
    rintro x y ⟨m₁, hm₁, hp₁, hx⟩ ⟨m₂, hm₂, hp₂, hy⟩
    refine ⟨m₁ * m₂, mul_pos hm₁ hm₂, fun h => (p.2.dvd_mul.mp h).elim hp₁ hp₂, ?_⟩
    have ha : (m₁ * m₂) • x = 0 := by rw [mul_comm, mul_smul, hx, smul_zero]
    have hb : (m₁ * m₂) • y = 0 := by rw [mul_smul, hy, smul_zero]
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := by
    rintro x ⟨m, hm, hp, hx⟩
    exact ⟨m, hm, hp, by rw [smul_neg, hx, neg_zero]⟩

private lemma pCircle_inf_pPrimeToCircle (p : Nat.Primes) :
    pCircle p ⊓ pPrimeToCircle p = ⊥ := by
  ext x
  simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨m, _, hnd, hm⟩⟩
    have hcop : Nat.Coprime (p.1 ^ k) m := (p.2.coprime_iff_not_dvd.mpr hnd).pow_left k
    have hbez : (1 : ℤ) = ((p.1 ^ k : ℕ) : ℤ) * Nat.gcdA (p.1 ^ k) m + (m : ℤ) * Nat.gcdB (p.1 ^ k) m := by
      have h := Nat.gcd_eq_gcd_ab (p.1 ^ k) m
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have h1 : (((p.1 ^ k : ℕ) : ℤ) * Nat.gcdA (p.1 ^ k) m) • x = 0 := by
      rw [mul_comm, mul_smul, natCast_zsmul, hk, smul_zero]
    have h2 : ((m : ℤ) * Nat.gcdB (p.1 ^ k) m) • x = 0 := by
      rw [mul_comm, mul_smul, natCast_zsmul, hm, smul_zero]
    have hx : x = (1 : ℤ) • x := (one_zsmul x).symm
    rw [hx, hbez, add_smul, h1, h2, add_zero]
  · rintro rfl
    exact ⟨(pCircle p).zero_mem, (pPrimeToCircle p).zero_mem⟩

private lemma torsion_decomp_p (p : Nat.Primes) (x : TorsionCircle) :
    ∃! y : S1, y ∈ pCircle p ∧ (x : S1) - y ∈ pPrimeToCircle p := by
  obtain ⟨n, hn, hnx⟩ := x.2
  let k := padicValNat p.1 n
  have hpk_dvd : p.1 ^ k ∣ n := pow_padicValNat_dvd
  let m := n / p.1 ^ k
  have hmul : p.1 ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
  have hnd : ¬ p.1 ∣ m := by
    intro hpm
    have h1 : p.1 ^ (k + 1) ∣ n := by rw [← hmul, pow_succ]; exact mul_dvd_mul_left _ hpm
    have h2 : k + 1 ≤ k := (padicValNat_dvd_iff_le hn.ne').mp h1
    omega
  have hcop : Nat.Coprime (p.1 ^ k) m := (p.2.coprime_iff_not_dvd.mpr hnd).pow_left k
  let u := Nat.gcdA (p.1 ^ k) m
  let v := Nat.gcdB (p.1 ^ k) m
  have hbez : (1 : ℤ) = ((p.1 ^ k : ℕ) : ℤ) * u + (m : ℤ) * v := by
    have h := Nat.gcd_eq_gcd_ab (p.1 ^ k) m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  let y : S1 := ((m : ℤ) * v) • (x : S1)
  have hyp : y ∈ pCircle p := ⟨k, by
    change (p.1 ^ k) • (((m : ℤ) * v) • (x : S1)) = 0
    rw [← natCast_zsmul, ← mul_smul, show ((p.1 ^ k : ℕ) : ℤ) * ((m : ℤ) * v) = v * (n : ℤ) by
      rw [← hmul]; push_cast; ring, mul_smul, natCast_zsmul, hnx, smul_zero]⟩
  have hdiff : (x : S1) - y = (((p.1 ^ k : ℕ) : ℤ) * u) • (x : S1) := by
    have h1 : (x : S1) = (1 : ℤ) • (x : S1) := (one_zsmul _).symm
    conv_lhs => rw [h1, hbez, add_smul]
    exact add_sub_cancel_right _ _
  have hyq : (x : S1) - y ∈ pPrimeToCircle p := ⟨m, hm_pos, hnd, by
    rw [hdiff, ← natCast_zsmul, ← mul_smul,
      show (m : ℤ) * (((p.1 ^ k : ℕ) : ℤ) * u) = u * (n : ℤ) by rw [← hmul]; push_cast; ring,
      mul_smul, natCast_zsmul, hnx, smul_zero]⟩
  refine ⟨y, ⟨hyp, hyq⟩, ?_⟩
  rintro y' ⟨hy'p, hy'q⟩
  have hsub_p : y' - y ∈ pCircle p := (pCircle p).sub_mem hy'p hyp
  have hsub_q : y' - y ∈ pPrimeToCircle p := by
    have hEq : y' - y = ((x : S1) - y) - ((x : S1) - y') := by abel
    rw [hEq]
    exact (pPrimeToCircle p).sub_mem hyq hy'q
  have hbot : y' - y ∈ (pCircle p ⊓ pPrimeToCircle p : AddSubgroup S1) := ⟨hsub_p, hsub_q⟩
  rw [pCircle_inf_pPrimeToCircle p, AddSubgroup.mem_bot] at hbot
  exact sub_eq_zero.mp hbot

/-- The profinite prime-`p` idempotent projection `End(ℚ/ℤ)`: acts as `1` on `S¹[p^∞]` and `0`
on every other prime circle `S¹[q^∞]` (`q ≠ p`). -/
def primeProj (p : Nat.Primes) : TorsionCircle →+ TorsionCircle where
  toFun x :=
    ⟨(torsion_decomp_p p x).choose, by
      obtain ⟨k, hk⟩ := (torsion_decomp_p p x).choose_spec.1.1
      exact ⟨p.1 ^ k, pow_pos p.2.pos k, hk⟩⟩
  map_zero' := by
    apply Subtype.ext
    exact ((torsion_decomp_p p 0).choose_spec.2 0 ⟨(pCircle p).zero_mem, by
      simp [(pPrimeToCircle p).zero_mem]⟩).symm
  map_add' x y := by
    apply Subtype.ext
    set px := (torsion_decomp_p p x).choose
    set py := (torsion_decomp_p p y).choose
    have hpx := (torsion_decomp_p p x).choose_spec.1
    have hpy := (torsion_decomp_p p y).choose_spec.1
    have hsum : px + py ∈ pCircle p ∧ ((x + y : TorsionCircle) : S1) - (px + py) ∈ pPrimeToCircle p := by
      refine ⟨(pCircle p).add_mem hpx.1 hpy.1, ?_⟩
      have hEq : ((x + y : TorsionCircle) : S1) - (px + py) = ((x : S1) - px) + ((y : S1) - py) := by
        rw [AddSubgroup.coe_add]; abel
      rw [hEq]
      exact (pPrimeToCircle p).add_mem hpx.2 hpy.2
    exact ((torsion_decomp_p p (x + y)).choose_spec.2 (px + py) hsum).symm

/-- **Theorem 3 — Prime Separation Tears the Circle (`primeProj` Is a Discontinuous Idempotent):**
For every prime `p`, the profinite projection `primeProj p : ℚ/ℤ →+ ℚ/ℤ` is a nontrivial
algebraic idempotent (`e ∘ e = e`, `e = 1` on `S¹[p^∞]`, `e = 0` on `S¹[q^∞]`), yet it is
**discontinuous** at `0` in the circle metric (witnessed explicitly by
`1/(p(p^k + 1)) = 1/p - p^(k-1)/(p^k + 1)`). -/
theorem primeProj_discontinuous (p : Nat.Primes) :
    (∀ x : TorsionCircle, primeProj p (primeProj p x) = primeProj p x) ∧
    (∀ x : TorsionCircle, (x : S1) ∈ pCircle p → primeProj p x = x) ∧
    (∀ x : TorsionCircle, (x : S1) ∈ pPrimeToCircle p → primeProj p x = 0) ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : TorsionCircle, ‖(x : S1)‖ < δ → ‖((primeProj p x : TorsionCircle) : S1)‖ < ε) := by
  have hon_p : ∀ x : TorsionCircle, (x : S1) ∈ pCircle p → primeProj p x = x := by
    intro x hx
    apply Subtype.ext
    exact ((torsion_decomp_p p x).choose_spec.2 (x : S1) ⟨hx, by
      rw [sub_self]; exact (pPrimeToCircle p).zero_mem⟩).symm
  have hon_q : ∀ x : TorsionCircle, (x : S1) ∈ pPrimeToCircle p → primeProj p x = 0 := by
    intro x hx
    apply Subtype.ext
    exact ((torsion_decomp_p p x).choose_spec.2 0 ⟨(pCircle p).zero_mem, by
      simpa using hx⟩).symm
  have hidem : ∀ x : TorsionCircle, primeProj p (primeProj p x) = primeProj p x := fun x =>
    hon_p (primeProj p x) (torsion_decomp_p p x).choose_spec.1.1
  refine ⟨hidem, hon_p, hon_q, fun hcont => ?_⟩
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
  obtain ⟨δ, hδ, hsm⟩ := hcont (1 / (p.1 : ℝ)) (one_div_pos.mpr hp_pos)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ * (p.1 : ℝ)))
  have hpk_gt : 1 / (δ * (p.1 : ℝ)) < (p.1 : ℝ) ^ (k + 1) := by
    have h2 : (2 : ℝ) ^ (k + 1) ≤ (p.1 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p.2.two_le) (k + 1)
    have hk2 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
      exact_mod_cast this
    exact lt_of_lt_of_le (lt_trans hk hk2) h2
  let m : ℕ := p.1 ^ (k + 1) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hpm_pos : 0 < p.1 * m := mul_pos p.2.pos hm_pos
  have hnd : ¬ p.1 ∣ m := by
    intro hdiv
    have h1 : p.1 ∣ p.1 ^ (k + 1) := dvd_pow_self p.1 (Nat.succ_ne_zero k)
    have h2 : p.1 ∣ 1 := (Nat.dvd_add_right h1).mp hdiv
    exact p.2.ne_one (Nat.dvd_one.mp h2)
  let xk : TorsionCircle := ⟨circleMk (1 / ((p.1 * m : ℕ) : ℝ)), by
    simpa using circleMk_rat_mem_torsion 1 hpm_pos⟩
  let yp : TorsionCircle := ⟨circleMk (1 / (p.1 : ℝ)), by
    simpa using circleMk_rat_mem_torsion 1 p.2.pos⟩
  let yq : TorsionCircle := ⟨circleMk (((p.1 ^ k : ℕ) : ℝ) / (m : ℝ)), by
    simpa using circleMk_rat_mem_torsion (p.1 ^ k : ℕ) hm_pos⟩
  have hsplit : xk = yp - yq := by
    apply Subtype.ext
    change circleMk (1 / ((p.1 * m : ℕ) : ℝ)) =
      circleMk (1 / (p.1 : ℝ)) - circleMk (((p.1 ^ k : ℕ) : ℝ) / (m : ℝ))
    rw [← map_sub]
    congr 1
    dsimp only [m]
    push_cast [pow_succ]
    have hp0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have hm0 : (p.1 : ℝ) ^ k * (p.1 : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hyp_mem : (yp : S1) ∈ pCircle p := ⟨1, by
    change p.1 ^ 1 • circleMk (1 / (p.1 : ℝ)) = 0
    rw [pow_one, ← map_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr p.2.ne_zero)]
    exact circleMk_one⟩
  have hyq_mem : (yq : S1) ∈ pPrimeToCircle p := ⟨m, hm_pos, hnd, by
    change m • circleMk (((p.1 ^ k : ℕ) : ℝ) / (m : ℝ)) = 0
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]
    exact circleMk_natCast (p.1 ^ k)⟩
  have hproj : primeProj p xk = yp := by
    rw [hsplit, map_sub, hon_p yp hyp_mem, hon_q yq hyq_mem, sub_zero]
  have hxk_lt : ‖(xk : S1)‖ < δ := by
    have hle := circleMk_norm_le_abs (1 / ((p.1 * m : ℕ) : ℝ))
    have hpos : (0 : ℝ) < ((p.1 * m : ℕ) : ℝ) := Nat.cast_pos.mpr hpm_pos
    rw [abs_of_pos (one_div_pos.mpr hpos)] at hle
    have hlt : 1 / ((p.1 * m : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hpos]
      have h1 := (div_lt_iff₀ (mul_pos hδ hp_pos)).mp hpk_gt
      have hcast : ((p.1 * m : ℕ) : ℝ) = (p.1 : ℝ) * ((p.1 : ℝ) ^ (k + 1) + 1) := by
        dsimp only [m]; push_cast; rfl
      rw [hcast]; nlinarith
    exact lt_of_le_of_lt hle hlt
  have hlt_norm := hsm xk hxk_lt
  rw [hproj] at hlt_norm
  have hyp_norm : ‖(yp : S1)‖ = 1 / (p.1 : ℝ) := by
    have hle : |1 / (p.1 : ℝ)| ≤ 1 / 2 := by
      rw [abs_of_pos (one_div_pos.mpr hp_pos)]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.2.two_le)
    exact (circleMk_norm_eq_abs hle).trans (abs_of_pos (one_div_pos.mpr hp_pos))
  linarith

/-! ### Part 2: Deriving Archimedean Size `|a|` as Stretching & Fiber Geometry -/

/-- **Theorem 4 — Exact Metric Stretching (`|a|` Is the Exact Lipschitz Constant on `S¹`):**
On `(S¹, dist)`, `|a|` is the exact minimal Lipschitz constant of `endOfInt a`. -/
theorem circleEnd_lipschitz_exact (a : ℤ) :
    (∀ x y : S1, dist (endOfInt a x) (endOfInt a y) ≤ (a.natAbs : ℝ) * dist x y) ∧
    (∀ L : ℝ, (∀ x y : S1, dist (endOfInt a x) (endOfInt a y) ≤ L * dist x y) →
      (a.natAbs : ℝ) ≤ L) := by
  constructor
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, endOfInt_apply, endOfInt_apply, ← smul_sub]
    exact norm_zsmul_le_circle a (x - y)
  · intro L hL
    rcases eq_or_ne a 0 with rfl | ha
    · have h1 := hL (circleMk (1 / 4)) 0
      simp only [endOfInt_apply, zero_zsmul, dist_self, dist_zero_right] at h1
      have hnorm : ‖circleMk (1 / 4)‖ = 1 / 4 := by
        rw [circleMk_norm_eq_abs (by norm_num), abs_of_pos (by norm_num)]
      rw [hnorm] at h1
      simp only [Int.natAbs_zero, Nat.cast_zero]
      linarith
    · set d := a.natAbs
      have hd : 0 < d := Int.natAbs_pos.mpr ha
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      let x := circleMk (1 / (2 * (d : ℝ)))
      have h1 := hL x 0
      simp only [endOfInt_apply, zsmul_zero, dist_zero_right] at h1
      have hx_norm : ‖x‖ = 1 / (2 * (d : ℝ)) := by
        have hle : |1 / (2 * (d : ℝ))| ≤ 1 / 2 := by
          rw [abs_of_pos (by positivity)]
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact (circleMk_norm_eq_abs hle).trans (abs_of_pos (by positivity))
      have hax_norm : ‖a • x‖ = 1 / 2 := by
        have hsmul : a • x = circleMk ((a : ℝ) / (2 * (d : ℝ))) := by
          change a • circleMk (1 / (2 * (d : ℝ))) = _
          rw [← map_zsmul, zsmul_eq_mul]; ring_nf
        have habs_int : |(a : ℝ)| = (d : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have habs : |(a : ℝ) / (2 * (d : ℝ))| = 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ)), habs_int]
          field_simp
        rw [hsmul, circleMk_norm_eq_abs (by linarith), habs]
      rw [hx_norm, hax_norm] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      field_simp at hmul
      linarith

/-- The `m`-torsion subgroup `S¹[m] = {x ∈ S¹ | m • x = 0}` for `m : ℕ`. -/
def nTorsion (m : ℕ) : AddSubgroup S1 where
  carrier := {x : S1 | m • x = 0}
  zero_mem' := nsmul_zero m
  add_mem' hx hy := by change m • (_ + _) = 0; rw [smul_add, hx, hy, add_zero]
  neg_mem' hx := by change m • (-_) = 0; rw [smul_neg, hx, neg_zero]

/-- Canonical additive isomorphism `ZMod m ≃+ S¹[m]` (`k ↦ π(k / m)`) for every `m > 0`. -/
def nTorsionEquiv (m : ℕ) (hm : 0 < m) : ZMod m ≃+ nTorsion m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmem : ∀ k : ZMod m, circleMk ((k.val : ℝ) / (m : ℝ)) ∈ nTorsion m := fun k => by
    change m • circleMk ((k.val : ℝ) / (m : ℝ)) = 0
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    exact circleMk_natCast k.val
  let f : ZMod m →+ nTorsion m :=
    { toFun := fun k => ⟨circleMk ((k.val : ℝ) / (m : ℝ)), hmem k⟩
      map_zero' := by apply Subtype.ext; simp [circleMk]
      map_add' := fun k₁ k₂ => by
        apply Subtype.ext
        change circleMk ((((k₁ + k₂).val : ℕ) : ℝ) / (m : ℝ)) =
          circleMk ((k₁.val : ℝ) / (m : ℝ)) + circleMk ((k₂.val : ℝ) / (m : ℝ))
        rw [← map_add, circleMk_eq_iff]
        have hmod : (k₁ + k₂).val = (k₁.val + k₂.val) % m := ZMod.val_add k₁ k₂
        have hdiv : m * ((k₁.val + k₂.val) / m) + (k₁.val + k₂.val) % m = k₁.val + k₂.val :=
          Nat.div_add_mod (k₁.val + k₂.val) m
        refine ⟨-(((k₁.val + k₂.val) / m : ℕ) : ℤ), ?_⟩
        rw [hmod]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hdivR : (m : ℝ) * (((k₁.val + k₂.val) / m : ℕ) : ℝ) +
            (((k₁.val + k₂.val) % m : ℕ) : ℝ) = (k₁.val : ℝ) + (k₂.val : ℝ) := by
          exact_mod_cast hdiv
        rw [Int.cast_neg, Int.cast_natCast]
        field_simp
        linarith }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro k₁ k₂ heq
    have h1 : circleMk ((k₁.val : ℝ) / (m : ℝ)) = circleMk ((k₂.val : ℝ) / (m : ℝ)) :=
      congrArg Subtype.val heq
    obtain ⟨t, ht⟩ := (circleMk_eq_iff _ _).mp h1
    have hmul : (t : ℝ) * (m : ℝ) = (k₁.val : ℝ) - (k₂.val : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp at ht; linarith
    have hmulZ : t * (m : ℤ) = (k₁.val : ℤ) - (k₂.val : ℤ) := by
      apply Int.cast_injective (α := ℝ); push_cast; exact hmul
    have hk1 : k₁.val < m := k₁.val_lt
    have hk2 : k₂.val < m := k₂.val_lt
    have ht0 : t = 0 := by nlinarith
    rw [ht0, zero_mul] at hmulZ
    have hval : k₁.val = k₂.val := by omega
    exact (ZMod.val_injective m) hval
  · rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    change m • circleMk r = 0 at hy
    rw [← map_nsmul, nsmul_eq_mul, circleMk_eq_zero_iff] at hy
    obtain ⟨t, ht⟩ := hy
    let k : ZMod m := (t : ZMod m)
    refine ⟨k, Subtype.ext ?_⟩
    change circleMk ((k.val : ℝ) / (m : ℝ)) = circleMk r
    rw [circleMk_eq_iff]
    have hcast : ((k.val : ℤ) : ZMod m) = (t : ZMod m) := by simp [k]
    have hdvd : (m : ℤ) ∣ (k.val : ℤ) - t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hqR : (k.val : ℝ) - (t : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp
    linarith

lemma endOfInt_ker_eq_nTorsion (a : ℤ) :
    (endOfInt a).hom.toAddMonoidHom.ker = nTorsion a.natAbs := by
  ext x
  simp only [AddMonoidHom.mem_ker, ContinuousAddMonoidHom.coe_toAddMonoidHom]
  change a • x = 0 ↔ a.natAbs • x = 0
  rcases Int.natAbs_eq a with h | h
  · conv_lhs => rw [h]
    rw [natCast_zsmul]
  · have hneg : a = -(a.natAbs : ℤ) := by omega
    conv_lhs => rw [hneg]
    rw [neg_zsmul, neg_eq_zero, natCast_zsmul]

/-- **Theorem 5 — Exact Fiber / Kernel Geometry (`ker φ_a ≃+ ZMod |a|`):**
For every nonzero integer `a`, the kernel `ker (endOfInt a) ⊂ S¹` is a regular `|a|`-gon
isomorphic to `ZMod |a|`, hence has exact cardinality `|a|`. For `a = 0`, `ker = ⊤`. -/
theorem circleEnd_ker_card (a : ℤ) :
    (a ≠ 0 → Nonempty (ZMod a.natAbs ≃+ (endOfInt a).hom.toAddMonoidHom.ker) ∧
      Nat.card (endOfInt a).hom.toAddMonoidHom.ker = a.natAbs) ∧
    (a = 0 → (endOfInt a).hom.toAddMonoidHom.ker = ⊤) := by
  constructor
  · intro ha
    have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
    have : NeZero a.natAbs := ⟨hpos.ne'⟩
    have heq := endOfInt_ker_eq_nTorsion a
    let e : ZMod a.natAbs ≃+ (endOfInt a).hom.toAddMonoidHom.ker :=
      (nTorsionEquiv a.natAbs hpos).trans (AddEquiv.subsemigroupCongr (by rw [heq]))
    refine ⟨⟨e⟩, ?_⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  · rintro rfl
    ext x
    simp only [AddMonoidHom.mem_ker, ContinuousAddMonoidHom.coe_toAddMonoidHom, AddSubgroup.mem_top,
      iff_true]
    exact zero_zsmul x

/-! ### Part 3: Deriving Primes, Prime Factorization & `p`-adic Valuations on `S¹` -/

/-- The `k`-th `p`-torsion shell `S¹[p^k] = {x ∈ S¹ | p^k • x = 0}`. -/
def pShell (p : Nat.Primes) (k : ℕ) : AddSubgroup S1 := nTorsion (p.1 ^ k)

/-- **Theorem 6 — Geometric Characterization of Prime Numbers on `S¹`:**
An integer `m ≥ 2` is **prime** if and only if the finite kernel `ker (endOfInt m) ⊂ S¹`
is a **simple** (indivisible) subgroup — it has no proper nontrivial subgroups. -/
theorem prime_iff_simple_circle_kernel (m : ℕ) (hm : 2 ≤ m) :
    m.Prime ↔
      ∀ H : AddSubgroup (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker, H = ⊥ ∨ H = ⊤ := by
  have hm_pos : 0 < m := by omega
  have hker_card : Nat.card (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker = m := by
    simpa using (circleEnd_ker_card (m : ℤ)).1 (by omega) |>.2
  have : Finite (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker :=
    Nat.finite_of_card_ne_zero (by rw [hker_card]; omega)
  constructor
  · intro hp H
    have : Finite H := Subtype.finite
    have hdvd : Nat.card H ∣ m := ⟨H.index, ((AddSubgroup.card_mul_index H).trans hker_card).symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hm'
    · left
      ext ⟨x, hx⟩
      simp only [AddSubgroup.mem_bot]
      constructor
      · intro hxH
        let _ : Fintype H := Fintype.ofFinite H
        have hcard1 : Fintype.card H = 1 := by rwa [← Nat.card_eq_fintype_card]
        have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        exact congrArg Subtype.val (Subsingleton.elim (⟨⟨x, hx⟩, hxH⟩ : H) 0)
      · intro hx0; rw [hx0]; exact H.zero_mem
    · right
      let _ : Fintype (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker := Fintype.ofFinite _
      let _ : Fintype H := Fintype.ofFinite _
      have hcard_eq : Fintype.card H = Fintype.card (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hker_card, hm']
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      have hbij : Function.Bijective (Subtype.val : H → (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩
      obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
      exact hyx ▸ hy
  · intro hsimple
    rw [Nat.prime_def_lt]
    refine ⟨hm, fun d hlt hd => ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
    let H : AddSubgroup (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker :=
      { carrier := {x | d • (x : S1) = 0}
        zero_mem' := nsmul_zero d
        add_mem' := fun hx hy => by
          change d • ((_ : S1) + (_ : S1)) = 0
          rw [smul_add, hx, hy, add_zero]
        neg_mem' := fun hx => by
          change d • (- (_ : S1)) = 0
          rw [smul_neg, hx, neg_zero] }
    have hH_equiv : nTorsion d ≃ H :=
      { toFun := fun ⟨y, hy⟩ => ⟨⟨y, by
          rw [endOfInt_ker_eq_nTorsion]
          obtain ⟨q, hq⟩ := hd
          change (m : ℤ).natAbs • y = 0
          rw [Int.natAbs_natCast, hq, mul_comm, mul_smul]
          change q • (d • y) = 0
          rw [hy, smul_zero]⟩, hy⟩
        invFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, hy⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hH_card : Nat.card H = d := by
      rw [← Nat.card_congr hH_equiv, ← Nat.card_congr (nTorsionEquiv d hd_pos).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card]
    rcases hsimple H with hbot | htop
    · have h1 : Nat.card H = 1 := by
        rw [hbot]; exact Nat.card_unique
      omega
    · have hm' : Nat.card H = m := by
        have e : H ≃ (endOfInt (m : ℤ)).hom.toAddMonoidHom.ker :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, htop.symm ▸ AddSubgroup.mem_top x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, hker_card]
      omega

/-- **Theorem 7 — `p`-adic Valuations, `p`-Circle Automorphisms & FTA on `S¹`:**
For every nonzero integer `a` and every prime `p`:
1. `p^k ∣ |a|` iff `φ_a` collapses the `k`-th `p`-torsion shell `S¹[p^k]` to `0`.
2. The `p`-primary kernel `ker φ_a ∩ S¹[p^∞]` equals `S¹[p^{v_p(|a|)}]` and has exact order `p^{v_p(|a|)}`.
3. `φ_a` restricts to a bijection (automorphism) of `S¹[p^∞]` iff `p ∤ a`.
4. **Fundamental Theorem of Arithmetic on `S¹`:**
   `Nat.card (ker φ_a) = ∏_{p ∣ a} Nat.card (ker φ_a ∩ S¹[p^∞])`. -/
theorem circleEnd_p_kernel_valuation {a : ℤ} (ha : a ≠ 0) :
    (∀ (p : Nat.Primes) (k : ℕ),
      p.1 ^ k ∣ a.natAbs ↔ pShell p k ≤ (endOfInt a).hom.toAddMonoidHom.ker) ∧
    (∀ p : Nat.Primes,
      (endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p = pShell p (padicValNat p.1 a.natAbs) ∧
      Nat.card ((endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p : AddSubgroup S1) =
        p.1 ^ padicValNat p.1 a.natAbs) ∧
    (∀ p : Nat.Primes,
      (¬ (p.1 : ℤ) ∣ a) ↔
        Function.Bijective (fun x : pCircle p =>
          (⟨endOfInt a (x : S1), by
            obtain ⟨k, hk⟩ := x.2
            exact ⟨k, by change (p.1 ^ k) • (a • (x : S1)) = 0; rw [← natCast_zsmul, ← mul_smul,
              mul_comm, mul_smul, natCast_zsmul, hk, smul_zero]⟩⟩ : pCircle p))) ∧
    Nat.card (endOfInt a).hom.toAddMonoidHom.ker =
      ∏ p ∈ a.natAbs.primeFactors.attach,
        Nat.card ((endOfInt a).hom.toAddMonoidHom.ker ⊓
          pCircle ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : AddSubgroup S1) := by
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hshell : ∀ (p : Nat.Primes) (k : ℕ),
      p.1 ^ k ∣ a.natAbs ↔ pShell p k ≤ (endOfInt a).hom.toAddMonoidHom.ker := by
    intro p k
    rw [endOfInt_ker_eq_nTorsion]
    constructor
    · rintro ⟨q, hq⟩ x hx
      change a.natAbs • x = 0
      rw [hq, mul_comm, mul_smul]
      change q • ((p.1 ^ k) • x) = 0
      rw [hx, smul_zero]
    · intro hle
      have hmem : circleMk (1 / ((p.1 ^ k : ℕ) : ℝ)) ∈ pShell p k := by
        change (p.1 ^ k) • circleMk (1 / ((p.1 ^ k : ℕ) : ℝ)) = 0
        rw [← map_nsmul, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero k p.2.ne_zero))]
        exact circleMk_one
      have h0 : a.natAbs • circleMk (1 / ((p.1 ^ k : ℕ) : ℝ)) = 0 := hle hmem
      rw [← map_nsmul, nsmul_eq_mul, mul_one_div, circleMk_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      have hmul : (t : ℝ) * ((p.1 ^ k : ℕ) : ℝ) = (a.natAbs : ℝ) := by
        have hne : ((p.1 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k p.2.ne_zero)
        field_simp at ht; linarith
      have hmulZ : t * ((p.1 ^ k : ℕ) : ℤ) = (a.natAbs : ℤ) := by
        apply Int.cast_injective (α := ℝ)
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
        exact hmul
      have hdvdZ : ((p.1 ^ k : ℕ) : ℤ) ∣ (a.natAbs : ℤ) := ⟨t, by linarith⟩
      exact Int.natCast_dvd_natCast.mp hdvdZ
  have hpk : ∀ p : Nat.Primes,
      (endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p = pShell p (padicValNat p.1 a.natAbs) ∧
      Nat.card ((endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p : AddSubgroup S1) =
        p.1 ^ padicValNat p.1 a.natAbs := by
    intro p
    have hEq : (endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p =
        pShell p (padicValNat p.1 a.natAbs) := by
      ext x
      rw [AddSubgroup.mem_inf, endOfInt_ker_eq_nTorsion]
      constructor
      · rintro ⟨ha0, ⟨k, hk⟩⟩
        change a.natAbs • x = 0 at ha0
        let v := padicValNat p.1 a.natAbs
        have hv_dvd : p.1 ^ v ∣ a.natAbs := pow_padicValNat_dvd
        let u := a.natAbs / p.1 ^ v
        have hu_mul : p.1 ^ v * u = a.natAbs := Nat.mul_div_cancel' hv_dvd
        have hnd : ¬ p.1 ∣ u := by
          intro hpu
          have h1 : p.1 ^ (v + 1) ∣ a.natAbs := by rw [← hu_mul, pow_succ]; exact mul_dvd_mul_left _ hpu
          have h2 : v + 1 ≤ v := (padicValNat_dvd_iff_le ha_pos.ne').mp h1
          omega
        by_cases hkv : k ≤ v
        · change (p.1 ^ v) • x = 0
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkv
          rw [hd, pow_add, mul_comm, mul_smul, hk, smul_zero]
        · push Not at hkv
          have hcop : Nat.Coprime u (p.1 ^ (k - v)) :=
            ((p.2.coprime_iff_not_dvd.mpr hnd).pow_left (k - v)).symm
          have hbez : (1 : ℤ) = (u : ℤ) * Nat.gcdA u (p.1 ^ (k - v)) +
              ((p.1 ^ (k - v) : ℕ) : ℤ) * Nat.gcdB u (p.1 ^ (k - v)) := by
            have h := Nat.gcd_eq_gcd_ab u (p.1 ^ (k - v))
            rw [hcop.gcd_eq_one, Nat.cast_one] at h
            exact h
          have ht1 : ((u : ℤ) * Nat.gcdA u (p.1 ^ (k - v))) • ((p.1 ^ v) • x) = 0 := by
            rw [mul_comm, mul_smul, natCast_zsmul, ← mul_smul, mul_comm u (p.1 ^ v), hu_mul,
              ha0, smul_zero]
          have ht2 : (((p.1 ^ (k - v) : ℕ) : ℤ) * Nat.gcdB u (p.1 ^ (k - v))) • ((p.1 ^ v) • x) = 0 := by
            rw [mul_comm, mul_smul, natCast_zsmul, ← mul_smul, ← pow_add,
              Nat.sub_add_cancel hkv.le, hk, smul_zero]
          change (p.1 ^ v) • x = 0
          have h1 : (p.1 ^ v) • x = (1 : ℤ) • ((p.1 ^ v) • x) := (one_zsmul _).symm
          rw [h1, hbez, add_smul, ht1, ht2, add_zero]
      · intro hx
        refine ⟨?_, ⟨padicValNat p.1 a.natAbs, hx⟩⟩
        rw [← endOfInt_ker_eq_nTorsion]
        exact (hshell p (padicValNat p.1 a.natAbs)).mp pow_padicValNat_dvd hx
    have : NeZero (p.1 ^ padicValNat p.1 a.natAbs) := ⟨pow_ne_zero _ p.2.ne_zero⟩
    have hcard : Nat.card ((endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p : AddSubgroup S1) =
        p.1 ^ padicValNat p.1 a.natAbs := by
      rw [hEq, pShell, ← Nat.card_congr (nTorsionEquiv _ (pow_pos p.2.pos _)).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card]
    exact ⟨hEq, hcard⟩
  have hbij : ∀ p : Nat.Primes,
      (¬ (p.1 : ℤ) ∣ a) ↔
        Function.Bijective (fun x : pCircle p =>
          (⟨endOfInt a (x : S1), by
            obtain ⟨k, hk⟩ := x.2
            exact ⟨k, by change (p.1 ^ k) • (a • (x : S1)) = 0; rw [← natCast_zsmul, ← mul_smul,
              mul_comm, mul_smul, natCast_zsmul, hk, smul_zero]⟩⟩ : pCircle p)) := by
    intro p
    constructor
    · intro hnd
      have hndN : ¬ p.1 ∣ a.natAbs := fun h => hnd (Int.natCast_dvd.mpr h)
      have hv0 : padicValNat p.1 a.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndN
      constructor
      · intro x y hxy
        apply Subtype.ext
        have hsub : (x : S1) - (y : S1) ∈ (endOfInt a).hom.toAddMonoidHom.ker ⊓ pCircle p := by
          refine ⟨?_, (pCircle p).sub_mem x.2 y.2⟩
          change a • ((x : S1) - (y : S1)) = 0
          rw [smul_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        rw [(hpk p).1, hv0, pShell, pow_zero] at hsub
        change (1 : ℕ) • ((x : S1) - (y : S1)) = 0 at hsub
        rw [one_nsmul] at hsub
        exact sub_eq_zero.mp hsub
      · intro y
        obtain ⟨k, hk⟩ := y.2
        have hcop : Nat.Coprime a.natAbs (p.1 ^ k) :=
          ((p.2.coprime_iff_not_dvd.mpr hndN).pow_left k).symm
        have hbez : (1 : ℤ) = (a.natAbs : ℤ) * Nat.gcdA a.natAbs (p.1 ^ k) +
            ((p.1 ^ k : ℕ) : ℤ) * Nat.gcdB a.natAbs (p.1 ^ k) := by
          have h := Nat.gcd_eq_gcd_ab a.natAbs (p.1 ^ k)
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h
        let s : ℤ := if 0 ≤ a then 1 else -1
        have hs : s * a = (a.natAbs : ℤ) := by
          dsimp only [s]; split_ifs with h0
          · rw [one_mul]; exact (Int.natAbs_of_nonneg h0).symm
          · have hlt : a < 0 := by omega
            have : (a.natAbs : ℤ) = -a := by omega
            linarith
        let c : ℤ := s * Nat.gcdA a.natAbs (p.1 ^ k)
        refine ⟨⟨c • (y : S1), ⟨k, by
          rw [← natCast_zsmul, ← mul_smul, mul_comm, mul_smul, natCast_zsmul, hk, smul_zero]⟩⟩,
          Subtype.ext ?_⟩
        change a • (c • (y : S1)) = (y : S1)
        have hac : a * c = (a.natAbs : ℤ) * Nat.gcdA a.natAbs (p.1 ^ k) := by
          calc a * c = (s * a) * Nat.gcdA a.natAbs (p.1 ^ k) := by dsimp only [c]; ring
            _ = (a.natAbs : ℤ) * Nat.gcdA a.natAbs (p.1 ^ k) := by rw [hs]
        have hpk0 : (((p.1 ^ k : ℕ) : ℤ) * Nat.gcdB a.natAbs (p.1 ^ k)) • (y : S1) = 0 := by
          rw [mul_comm, mul_smul, natCast_zsmul, hk, smul_zero]
        rw [← mul_smul, hac]
        have h1 : (y : S1) = (1 : ℤ) • (y : S1) := (one_zsmul _).symm
        conv_rhs => rw [h1, hbez, add_smul, hpk0, add_zero]
    · intro hbi hdiv
      have hdivN : p.1 ∣ a.natAbs := Int.natCast_dvd.mp hdiv
      have hmem : circleMk (1 / (p.1 : ℝ)) ∈ pCircle p := ⟨1, by
        change p.1 ^ 1 • circleMk (1 / (p.1 : ℝ)) = 0
        rw [pow_one, ← map_nsmul, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr p.2.ne_zero)]
        exact circleMk_one⟩
      have h0 : endOfInt a (circleMk (1 / (p.1 : ℝ))) = 0 := by
        have hle := (hshell p 1).mp (by simpa using hdivN)
        exact hle (by
          change (p.1 ^ 1) • circleMk (1 / (p.1 : ℝ)) = 0
          rw [pow_one, ← map_nsmul, nsmul_eq_mul,
            mul_one_div_cancel (Nat.cast_ne_zero.mpr p.2.ne_zero)]
          exact circleMk_one)
      have hinj := hbi.1 (a₁ := ⟨circleMk (1 / (p.1 : ℝ)), hmem⟩) (a₂ := 0) (by
        apply Subtype.ext; simpa using h0)
      have hzero : circleMk (1 / (p.1 : ℝ)) = 0 := congrArg Subtype.val hinj
      have hnorm : ‖circleMk (1 / (p.1 : ℝ))‖ = 1 / (p.1 : ℝ) := by
        have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
        have hle : |1 / (p.1 : ℝ)| ≤ 1 / 2 := by
          rw [abs_of_pos (one_div_pos.mpr hp_pos)]
          exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.2.two_le)
        exact (circleMk_norm_eq_abs hle).trans (abs_of_pos (one_div_pos.mpr hp_pos))
      rw [hzero, norm_zero] at hnorm
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
      have : (0 : ℝ) < 1 / (p.1 : ℝ) := one_div_pos.mpr hp_pos
      linarith
  have hfta : Nat.card (endOfInt a).hom.toAddMonoidHom.ker =
      ∏ p ∈ a.natAbs.primeFactors.attach,
        Nat.card ((endOfInt a).hom.toAddMonoidHom.ker ⊓
          pCircle ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : AddSubgroup S1) := by
    rw [(circleEnd_ker_card a).1 ha |>.2]
    have hfac := (Nat.prod_factorization_pow_eq_self ha_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_attach] at hfac
    refine hfac.trans (Finset.prod_congr rfl fun p _ => ?_)
    have hprime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact p.1.Prime := ⟨hprime⟩
    rw [Nat.factorization_def a.natAbs hprime]
    exact ((hpk ⟨p.1, hprime⟩).2).symm
  exact ⟨hshell, hpk, hbij, hfta⟩

/-! ### Part 4: Periodic Orbits on `S¹` = Big Witt Teichmüller Vector `[a]` & `p`-Derivations -/

/-- General finite uniform-fiber quotient counting lemma: if every equivalence class of `s`
has exact size `d`, then `d * Nat.card (Quotient s) = Fintype.card α`. -/
private lemma card_quotient_of_uniform_fibers {α : Type*} [Fintype α] (s : Setoid α)
    [DecidableRel s.r] (d : ℕ)
    (hfib : ∀ x₀ : α, (Finset.univ.filter (fun x : α => s.r x x₀)).card = d) :
    d * Nat.card (Quotient s) = Fintype.card α := by
  classical
  let _ : Fintype (Quotient s) := Quotient.fintype s
  rw [Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk s) (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset (Quotient s)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have hconst : ∀ c ∈ (Finset.univ : Finset (Quotient s)),
      (Finset.univ.filter (fun x : α => Quotient.mk s x = c)).card = d := by
    intro c _
    induction c using Quotient.ind with
    | _ x₀ =>
      have hset : (Finset.univ.filter (fun x : α => Quotient.mk s x = Quotient.mk s x₀)) =
          Finset.univ.filter (fun x : α => s.r x x₀) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Quotient.eq
      rw [hset]
      exact hfib x₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

/-- The fixed-point set of the `n`-th iterate `φ^[n]` on `S¹`. -/
def FixSet (φ : CircleEnd) (n : ℕ) : Set S1 := {x : S1 | (φ : S1 → S1)^[n] x = x}

/-- The set of points on `S¹` of **exact minimal period `d`** under `φ`. -/
def PrimPer (φ : CircleEnd) (d : ℕ) : Set S1 :=
  {x : S1 | (φ : S1 → S1)^[d] x = x ∧ ∀ e : ℕ, 0 < e → e < d → (φ : S1 → S1)^[e] x ≠ x}

lemma endOfInt_iterate (a : ℤ) (n : ℕ) (x : S1) :
    ((endOfInt a : S1 → S1)^[n]) x = (a ^ n) • x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, endOfInt_apply, ← mul_smul, pow_succ']

lemma fixSet_eq_ker (a : ℤ) (n : ℕ) :
    FixSet (endOfInt a) n = ((endOfInt (a ^ n - 1)).hom.toAddMonoidHom.ker : Set S1) := by
  ext x
  simp only [FixSet, SetLike.mem_coe, AddMonoidHom.mem_ker,
    ContinuousAddMonoidHom.coe_toAddMonoidHom]
  change ((endOfInt a : S1 → S1)^[n]) x = x ↔ (a ^ n - 1) • x = 0
  rw [endOfInt_iterate, sub_smul, one_zsmul, sub_eq_zero]

/-- Signed Lefschetz fixed-point index of `φ_a^n` on `S¹`. -/
def lefschetzIndex (a : ℤ) (n : ℕ) : ℤ :=
  Int.sign (1 - a ^ n) * (Nat.card (FixSet (endOfInt a) n) : ℤ)

/-- **Theorem 8 — Universal Lefschetz Trace = Big Witt Teichmüller Vector `[a]`:**
For **every** integer `a ∈ ℤ` (positive, zero, and negative!) and every `n ≥ 1`,
`L(φ_a^n) = 1 - a^n`, so `1 - L(φ_a^n) = a^n = [a](n)`. -/
theorem circleEnd_lefschetz_eq_teich (a : ℤ) (n : ℕ) :
    (a ^ n ≠ 1 → Nat.card (FixSet (endOfInt a) n) = (a ^ n - 1).natAbs) ∧
    lefschetzIndex a n = 1 - a ^ n ∧
    1 - lefschetzIndex a n = a ^ n := by
  have hcard : a ^ n ≠ 1 → Nat.card (FixSet (endOfInt a) n) = (a ^ n - 1).natAbs := fun hne => by
    rw [fixSet_eq_ker]
    exact (circleEnd_ker_card (a ^ n - 1)).1 (sub_ne_zero.mpr hne) |>.2
  have hlef : lefschetzIndex a n = 1 - a ^ n := by
    unfold lefschetzIndex
    rcases lt_trichotomy (1 - a ^ n) 0 with hlt | heq | hgt
    · have hne : a ^ n ≠ 1 := by omega
      rw [Int.sign_eq_neg_one_of_neg hlt, hcard hne]
      have hnat : ((a ^ n - 1).natAbs : ℤ) = a ^ n - 1 := Int.natAbs_of_nonneg (by omega)
      linarith
    · rw [heq, Int.sign_zero, zero_mul]
    · have hne : a ^ n ≠ 1 := by omega
      rw [Int.sign_eq_one_of_pos hgt, one_mul, hcard hne]
      have hnat : ((a ^ n - 1).natAbs : ℤ) = 1 - a ^ n := by
        rw [← Int.natAbs_neg, neg_sub]
        exact Int.natAbs_of_nonneg (by omega)
      exact hnat
  exact ⟨hcard, hlef, by linarith⟩

/-- Orbit equivalence relation on `PrimPer (endOfInt a) d` under iteration of `endOfInt a`. -/
def circleOrbitSetoid (a : ℤ) (d : ℕ) (hd : 0 < d) : Setoid (PrimPer (endOfInt a) d) where
  r x y := ∃ k : ℕ, k < d ∧ ((endOfInt a : S1 → S1)^[k]) x.1 = y.1
  iseqv :=
    { refl := fun x => ⟨0, hd, rfl⟩
      symm := by
        rintro x y ⟨k, hk, hxy⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · exact ⟨0, hd, hxy.symm⟩
        · refine ⟨d - k, by omega, ?_⟩
          rw [← hxy, ← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
          exact x.2.1
      trans := by
        rintro x y z ⟨k₁, _, h1⟩ ⟨k₂, _, h2⟩
        refine ⟨(k₂ + k₁) % d, Nat.mod_lt _ hd, ?_⟩
        have hcomp : ((endOfInt a : S1 → S1)^[k₂ + k₁]) x.1 = z.1 := by
          rw [Function.iterate_add_apply, h1, h2]
        have hper : ∀ m : ℕ, ((endOfInt a : S1 → S1)^[m]) x.1 =
            ((endOfInt a : S1 → S1)^[m % d]) x.1 := by
          intro m
          have hdiv := Nat.div_add_mod m d
          have hq : ∀ q : ℕ, ((endOfInt a : S1 → S1)^[d * q]) x.1 = x.1 := by
            intro q
            induction q with
            | zero => rfl
            | succ q ih =>
              rw [Nat.mul_succ, Function.iterate_add_apply, x.2.1, ih]
          conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hq (m / d)]
        rw [← hper (k₂ + k₁), hcomp] }

/-- The space of primitive closed orbits of length `d` of `endOfInt a` on `S¹`. -/
def CircleOrbits (a : ℤ) (d : ℕ) (hd : 0 < d) := Quotient (circleOrbitSetoid a d hd)

/-- Every primitive period-`d` orbit on `S¹` has exact size `d`, so `d * |Orbits| = |PrimPer|`. -/
private lemma circleOrbits_mul_card (a : ℤ) (d : ℕ) (hd : 0 < d)
    [Fintype (PrimPer (endOfInt a) d)] :
    d * Nat.card (CircleOrbits a d hd) = Nat.card (PrimPer (endOfInt a) d) := by
  classical
  rw [Nat.card_eq_fintype_card (α := PrimPer (endOfInt a) d)]
  unfold CircleOrbits
  refine card_quotient_of_uniform_fibers (circleOrbitSetoid a d hd) d fun x0 => ?_
  have hmem_orb : ∀ k : Fin d, ((endOfInt a : S1 → S1)^[k.1]) x0.1 ∈ PrimPer (endOfInt a) d := by
    intro k
    refine ⟨?_, fun e he_pos he_lt heq => ?_⟩
    · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, x0.2.1]
    · have hback := congrArg ((endOfInt a : S1 → S1)^[d - k.1]) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel k.2.le, x0.2.1,
        show d - k.1 + e + k.1 = e + d by omega, Function.iterate_add_apply, x0.2.1] at hback
      exact x0.2.2 e he_pos he_lt hback
  have hcard_eq : (Finset.univ.filter fun x : PrimPer (endOfInt a) d =>
      (circleOrbitSetoid a d hd).r x x0).card = (Finset.univ : Finset (Fin d)).card := by
    symm
    refine Finset.card_bij (fun k _ => ⟨((endOfInt a : S1 → S1)^[k.1]) x0.1, hmem_orb k⟩) ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (circleOrbitSetoid a d hd).symm ⟨k.1, k.2, rfl⟩⟩
    · intro k₁ _ k₂ _ heq
      have hv : ((endOfInt a : S1 → S1)^[k₁.1]) x0.1 = ((endOfInt a : S1 → S1)^[k₂.1]) x0.1 :=
        congrArg Subtype.val heq
      by_contra hne
      rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hback := congrArg ((endOfInt a : S1 → S1)^[d - k₂.1]) hv
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel k₂.2.le, x0.2.1] at hback
        exact x0.2.2 (d - k₂.1 + k₁.1) (by omega) (by omega) hback
      · have hback := congrArg ((endOfInt a : S1 → S1)^[d - k₁.1]) hv.symm
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel k₁.2.le, x0.2.1] at hback
        exact x0.2.2 (d - k₁.1 + k₂.1) (by omega) (by omega) hback
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨k, hk, hxy⟩ := (circleOrbitSetoid a d hd).symm hy.2
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, Subtype.ext hxy⟩
  simpa using hcard_eq

/-- The Joyal–Buium `p`-derivation `δ_p(a) = (a - a^p) / p` and Big Witt necklace coordinate
`M_d([a]) = (1/d) ∑_{xy=d} μ(x) a^y`. -/
def deltaInt (p : ℕ) (a : ℤ) : ℤ := (a - a ^ p) / (p : ℤ)

def neckTeich (a : ℤ) (d : ℕ) : ℤ :=
  if 0 < d then (∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * a ^ x.2) / (d : ℤ) else 0

private lemma sum_moebius_divisorsAntidiagonal_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) = 0 := by
  have h1 : ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) =
      ∑ k ∈ d.divisors, (moebius k : ℤ) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      exact Nat.mem_divisors.mpr ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
    · intro x hx y hy hEq
      rw [Nat.mem_divisorsAntidiagonal] at hx hy
      have hx1 : 0 < x.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hx; exact hx.2 hx.1.symm
      exact Prod.ext hEq (Nat.eq_of_mul_eq_mul_left hx1 (by rw [hx.1, hEq, hy.1]))
    · intro k hk
      rw [Nat.mem_divisors] at hk
      exact ⟨(k, d / k), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hk.1, hk.2⟩, rfl⟩
  rw [h1]
  have hmul : (moebius * (zeta : ArithmeticFunction ℤ)) d = (1 : ArithmeticFunction ℤ) d := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply] at hmul
  have h1d : (1 : ArithmeticFunction ℤ) d = 0 := by
    rw [ArithmeticFunction.one_apply, ite_eq_right (by omega)]
  have hsum_eq : ∑ x ∈ d.divisorsAntidiagonal, moebius x.1 * (zeta : ArithmeticFunction ℤ) x.2 =
      ∑ k ∈ d.divisors, (moebius k : ℤ) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      exact Nat.mem_divisors.mpr ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
    · intro x hx y hy hEq
      rw [Nat.mem_divisorsAntidiagonal] at hx hy
      have hx1 : 0 < x.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hx; exact hx.2 hx.1.symm
      exact Prod.ext hEq (Nat.eq_of_mul_eq_mul_left hx1 (by rw [hx.1, hEq, hy.1]))
    · intro k hk
      rw [Nat.mem_divisors] at hk
      exact ⟨(k, d / k), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hk.1, hk.2⟩, rfl⟩
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hx2 : x.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx; exact hx.2 hx.1.symm
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
  rw [hsum_eq, h1d] at hmul
  exact hmul

/-- **Theorem 9 — Periodic Orbits on `S¹` = Big Witt Necklace Coordinates `M_d([a])`:**
For every integer `a ≥ 2` and every `d ≥ 2`:
1. The number of points of exact minimal period `d` under `φ_a` on `S¹` is
   `∑_{xy=d} μ(x) a^y = d · M_d([a])`.
2. The exact number of **primitive closed orbits** of length `d` of `φ_a` on `S¹` is literally
   the Big Witt necklace coordinate `M_d([a])`. -/
theorem circleEnd_primPer_orbits {a : ℤ} (ha : 2 ≤ a) {d : ℕ} (hd : 2 ≤ d) :
    (Nat.card (PrimPer (endOfInt a) d) : ℤ) =
      ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * a ^ x.2 ∧
    (Nat.card (CircleOrbits a d (by omega)) : ℤ) = neckTeich a d := by
  classical
  have hfix_fin : ∀ n : ℕ, 0 < n → Finite (FixSet (endOfInt a) n) := fun n hn => by
    have hgt : 1 < a ^ n := one_lt_pow₀ (by omega : 1 < a) hn.ne'
    have hcard := (circleEnd_lefschetz_eq_teich a n).1 (by omega)
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hprim_fin : ∀ n : ℕ, 0 < n → Finite (PrimPer (endOfInt a) n) := fun n hn => by
    have := hfix_fin n hn
    exact Finite.Set.subset (FixSet (endOfInt a) n) fun x hx => hx.1
  have hsum_fix : ∀ n : ℕ, 0 < n →
      ∑ e ∈ n.divisors, (Nat.card (PrimPer (endOfInt a) e) : ℤ) = a ^ n - 1 := by
    intro n hn
    have := hfix_fin n hn
    let _ : Fintype (FixSet (endOfInt a) n) := Fintype.ofFinite _
    let hex : ∀ x : FixSet (endOfInt a) n, ∃ m : ℕ, 0 < m ∧ ((endOfInt a : S1 → S1)^[m]) x.1 = x.1 :=
      fun x => ⟨n, hn, x.2⟩
    have hmin_dvd : ∀ x : FixSet (endOfInt a) n,
        let e := Nat.find (hex x)
        e ∈ n.divisors ∧ x.1 ∈ PrimPer (endOfInt a) e := by
      intro x
      set e := Nat.find (hex x)
      have he_spec : 0 < e ∧ ((endOfInt a : S1 → S1)^[e]) x.1 = x.1 := Nat.find_spec (hex x)
      have hmin : ∀ j : ℕ, 0 < j → j < e → ((endOfInt a : S1 → S1)^[j]) x.1 ≠ x.1 := fun j hj hlt heq =>
        Nat.find_min (hex x) hlt ⟨hj, heq⟩
      have hdvd : e ∣ n := by
        rw [Nat.dvd_iff_mod_eq_zero]
        by_contra hmod
        have hpos : 0 < n % e := Nat.pos_of_ne_zero hmod
        have hlt : n % e < e := Nat.mod_lt n he_spec.1
        have hq : ∀ q : ℕ, ((endOfInt a : S1 → S1)^[e * q]) x.1 = x.1 := by
          intro q
          induction q with
          | zero => rfl
          | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, he_spec.2, ih]
        have hrem : ((endOfInt a : S1 → S1)^[n % e]) x.1 = x.1 := by
          calc ((endOfInt a : S1 → S1)^[n % e]) x.1
              = ((endOfInt a : S1 → S1)^[n % e]) (((endOfInt a : S1 → S1)^[e * (n / e)]) x.1) := by
                  rw [hq (n / e)]
            _ = ((endOfInt a : S1 → S1)^[n % e + e * (n / e)]) x.1 :=
                  (Function.iterate_add_apply _ _ _ _).symm
            _ = ((endOfInt a : S1 → S1)^[n]) x.1 :=
                  congrArg (fun k => ((endOfInt a : S1 → S1)^[k]) x.1) (by rw [add_comm, Nat.div_add_mod])
            _ = x.1 := x.2
        exact hmin (n % e) hpos hlt hrem
      exact ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, ⟨he_spec.2, hmin⟩⟩
    have hpart : Fintype.card (FixSet (endOfInt a) n) =
        ∑ e ∈ n.divisors, Nat.card (PrimPer (endOfInt a) e) := by
      let f : FixSet (endOfInt a) n → ℕ := fun x => Nat.find (hex x)
      have hfib := Finset.card_eq_sum_card_fiberwise (f := f)
        (s := (Finset.univ : Finset (FixSet (endOfInt a) n)))
        (t := n.divisors) (fun x _ => (hmin_dvd x).1)
      rw [Finset.card_univ] at hfib
      rw [hfib]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have := hprim_fin e he_pos
      let _ : Fintype (PrimPer (endOfInt a) e) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun x hx => ⟨x.1, by
        have h1 := (hmin_dvd x).2
        have h2 : f x = e := (Finset.mem_filter.mp hx).2
        rwa [← h2]⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        exact Subtype.ext (congrArg (Subtype.val : PrimPer (endOfInt a) e → S1) hEq)
      · intro y _
        have hy_fix : y.1 ∈ FixSet (endOfInt a) n := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors he
          have hiter : ∀ k : ℕ, ((endOfInt a : S1 → S1)^[e * k]) y.1 = y.1 := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, y.2.1, ih]
          change ((endOfInt a : S1 → S1)^[n]) y.1 = y.1
          rw [hq]; exact hiter q
        refine ⟨⟨y.1, hy_fix⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hle : f ⟨y.1, hy_fix⟩ ≤ e := Nat.find_min' (hex ⟨y.1, hy_fix⟩) ⟨he_pos, y.2.1⟩
        have hge : e ≤ f ⟨y.1, hy_fix⟩ := by
          by_contra hlt
          push Not at hlt
          have hspec := Nat.find_spec (hex ⟨y.1, hy_fix⟩)
          exact y.2.2 _ hspec.1 hlt hspec.2
        exact le_antisymm hle hge
    have hgt : 1 < a ^ n := one_lt_pow₀ (by omega : 1 < a) hn.ne'
    have hfix_card := (circleEnd_lefschetz_eq_teich a n).1 (by omega)
    rw [Nat.card_eq_fintype_card] at hfix_card
    have hnat : ∑ e ∈ n.divisors, Nat.card (PrimPer (endOfInt a) e) = (a ^ n - 1).natAbs := by
      linarith
    have hZ : ∑ e ∈ n.divisors, (Nat.card (PrimPer (endOfInt a) e) : ℤ) =
        ((a ^ n - 1).natAbs : ℤ) := by
      exact_mod_cast hnat
    rw [hZ, Int.natAbs_of_nonneg (by omega)]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun e => (Nat.card (PrimPer (endOfInt a) e) : ℤ))
    (g := fun n => a ^ n - 1)).mp hsum_fix d (by omega)
  have hprim_eq : (Nat.card (PrimPer (endOfInt a) d) : ℤ) =
      ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * a ^ x.2 := by
    simp only [Int.cast_id] at hinv
    rw [← hinv]
    have hsplit : ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * (a ^ x.2 - 1) =
        (∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * a ^ x.2) -
          (∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, sum_moebius_divisorsAntidiagonal_eq_zero hd, sub_zero]
  have := hprim_fin d (by omega)
  let _ : Fintype (PrimPer (endOfInt a) d) := Fintype.ofFinite _
  have horb_mul := circleOrbits_mul_card a d (by omega)
  have horb_Z : (d : ℤ) * (Nat.card (CircleOrbits a d (by omega)) : ℤ) =
      ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * a ^ x.2 := by
    rw [← hprim_eq]
    exact_mod_cast horb_mul
  refine ⟨hprim_eq, ?_⟩
  unfold neckTeich
  rw [ite_eq_left (by omega : 0 < d), ← horb_Z, Int.mul_ediv_cancel_left _ (by omega)]

/-- **Theorem 10 — Prime-Period Orbits on `S¹` = Joyal–Buium `p`-Derivation `δ_p(a)`:**
1. For every `a ≥ 2` and every prime `p`, the exact number of primitive period-`p` orbits of
   `φ_a` on `S¹` is **`-δ_p(a) = (a^p - a) / p`**.
2. For every negative `a ≤ -2` and every **odd** prime `p`, the exact number of primitive
   period-`p` orbits of `φ_a` on `S¹` is **`+δ_p(a) = (a - a^p) / p`**.
3. For `a ≥ 2` and prime `p`, `p` divides the number of primitive period-`p` orbits of `φ_a`
   iff `p ∣ δ_p(a)` (`p^2 ∣ a` when `p ∣ a`; base-`a` Wieferich prime when `p ∤ a`). -/
theorem circleEnd_prime_orbits_eq_delta (p : Nat.Primes) :
    (∀ a : ℤ, 2 ≤ a →
      (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) = -deltaInt p.1 a) ∧
    (∀ a : ℤ, a ≤ -2 → p.1 ≠ 2 →
      (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) = deltaInt p.1 a) ∧
    (∀ a : ℤ, 2 ≤ a →
      ((p.1 : ℤ) ∣ (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) ↔ (p.1 : ℤ) ∣ deltaInt p.1 a) ∧
      ((p.1 : ℤ) ∣ a →
        ((p.1 : ℤ) ∣ (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) ↔ (p.1 : ℤ) ^ 2 ∣ a))) := by
  have hdiv_prime : p.1.divisorsAntidiagonal = {(1, p.1), (p.1, 1)} := by
    ext ⟨x, y⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, _⟩
      rcases p.2.eq_one_or_self_of_dvd x ⟨y, hxy.symm⟩ with rfl | rfl
      · left; exact ⟨rfl, by simpa using hxy⟩
      · right; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left p.2.pos (by simpa using hxy)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨one_mul _, p.2.ne_zero⟩
      · exact ⟨mul_one _, p.2.ne_zero⟩
  have hferm : ∀ a : ℤ, (p.1 : ℤ) * deltaInt p.1 a = a - a ^ p.1 := fun a => by
    have h0 : ((a - a ^ p.1 : ℤ) : ZMod p.1) = 0 := by
      rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
    exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hpos_case : ∀ a : ℤ, 2 ≤ a →
      (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) = -deltaInt p.1 a := by
    intro a ha
    rw [(circleEnd_primPer_orbits ha p.2.two_le).2]
    unfold neckTeich
    rw [ite_eq_left p.2.pos, hdiv_prime,
      Finset.sum_pair (fun h => p.2.ne_one (congrArg Prod.fst h).symm)]
    simp only [moebius_apply_one, moebius_apply_prime p.2, pow_one]
    have hmul : (p.1 : ℤ) * (-deltaInt p.1 a) = 1 * a ^ p.1 + (-1) * a := by
      rw [mul_neg, hferm a]; ring
    rw [← hmul, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr p.2.ne_zero)]
  have hneg_case : ∀ a : ℤ, a ≤ -2 → p.1 ≠ 2 →
      (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) = deltaInt p.1 a := by
    intro a ha hp2
    have hodd : Odd p.1 := p.2.odd_of_ne_two hp2
    have hap_lt : a ^ p.1 < 0 := hodd.pow_neg (by omega)
    have hap_ne1 : a ^ p.1 ≠ 1 := by omega
    have ha_ne1 : a ^ 1 ≠ 1 := by rw [pow_one]; omega
    have hcard_p := (circleEnd_lefschetz_eq_teich a p.1).1 hap_ne1
    have hcard_1 := (circleEnd_lefschetz_eq_teich a 1).1 ha_ne1
    have : Finite (FixSet (endOfInt a) p.1) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_p]; omega)
    have : Finite (FixSet (endOfInt a) 1) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_1, pow_one]; omega)
    let _ : Fintype (FixSet (endOfInt a) p.1) := Fintype.ofFinite _
    let _ : Fintype (FixSet (endOfInt a) 1) := Fintype.ofFinite _
    have hsub : FixSet (endOfInt a) 1 ⊆ FixSet (endOfInt a) p.1 := fun x hx => by
      change ((endOfInt a : S1 → S1)^[p.1]) x = x
      have h1 : (endOfInt a : S1 → S1) x = x := hx
      have hiter : ∀ k : ℕ, ((endOfInt a : S1 → S1)^[k]) x = x := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, h1]
      exact hiter p.1
    have hprim_eq : PrimPer (endOfInt a) p.1 = FixSet (endOfInt a) p.1 \ FixSet (endOfInt a) 1 := by
      ext x
      simp only [PrimPer, Set.mem_sdiff]
      constructor
      · rintro ⟨hp, hmin⟩
        exact ⟨hp, hmin 1 Nat.one_pos p.2.one_lt⟩
      · rintro ⟨hp, hnot1⟩
        refine ⟨hp, fun e he_pos he_lt heq => ?_⟩
        have hbez : ∃ u v : ℕ, u * e = v * p.1 + 1 := by
          have he0 : (e : ZMod p.1) ≠ 0 := by
            intro h0
            have hd := (ZMod.natCast_eq_zero_iff e p.1).mp h0
            have := Nat.le_of_dvd he_pos hd; omega
          let u : ZMod p.1 := (e : ZMod p.1)⁻¹
          have hu : u * (e : ZMod p.1) = 1 := inv_mul_cancel₀ he0
          have hmod : (u.val * e) % p.1 = 1 := by
            have hcast : ((u.val * e : ℕ) : ZMod p.1) = 1 := by push_cast; simpa using hu
            have hval := congrArg ZMod.val hcast
            rw [ZMod.val_natCast, ZMod.val_one] at hval
            exact hval
          have hdiv := Nat.div_add_mod (u.val * e) p.1
          rw [hmod, mul_comm] at hdiv
          exact ⟨u.val, (u.val * e) / p.1, hdiv.symm⟩
        obtain ⟨u, v, huv⟩ := hbez
        have hiter_e : ∀ k : ℕ, ((endOfInt a : S1 → S1)^[k * e]) x = x := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
        have hiter_p : ∀ k : ℕ, ((endOfInt a : S1 → S1)^[k * p.1]) x = x := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]
        have hfix1 : ((endOfInt a : S1 → S1)^[1]) x = x := by
          have h1 := hiter_e u
          rw [huv, add_comm, Function.iterate_add_apply, hiter_p v] at h1
          exact h1
        exact hnot1 hfix1
    have hprim_iff : ∀ x : S1,
        x ∈ PrimPer (endOfInt a) p.1 ↔ x ∈ FixSet (endOfInt a) p.1 ∧ x ∉ FixSet (endOfInt a) 1 :=
      fun x => by simpa [Set.mem_sdiff] using Set.ext_iff.mp hprim_eq x
    have : Finite (PrimPer (endOfInt a) p.1) := by
      rw [hprim_eq]; exact Finite.Set.subset _ Set.sdiff_subset
    let _ : Fintype (PrimPer (endOfInt a) p.1) := Fintype.ofFinite _
    have hdiff_card : Nat.card (PrimPer (endOfInt a) p.1) + Nat.card (FixSet (endOfInt a) 1) =
        Nat.card (FixSet (endOfInt a) p.1) := by
      classical
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have e : (PrimPer (endOfInt a) p.1) ⊕ (FixSet (endOfInt a) 1) ≃ FixSet (endOfInt a) p.1 :=
        { toFun := fun s => s.elim
            (fun x => ⟨x.1, ((hprim_iff x.1).mp x.2).1⟩)
            (fun x => ⟨x.1, hsub x.2⟩)
          invFun := fun x =>
            if hx : x.1 ∈ FixSet (endOfInt a) 1 then Sum.inr ⟨x.1, hx⟩
            else Sum.inl ⟨x.1, (hprim_iff x.1).mpr ⟨x.2, hx⟩⟩
          left_inv := fun s => by
            cases s with
            | inl x =>
              have hnot : x.1 ∉ FixSet (endOfInt a) 1 := ((hprim_iff x.1).mp x.2).2
              simp [hnot]
            | inr x => simp [x.2]
          right_inv := fun x => by
            by_cases hx : x.1 ∈ FixSet (endOfInt a) 1 <;> simp [hx] }
      simpa [Fintype.card_sum] using Fintype.card_congr e
    rw [hcard_p, hcard_1] at hdiff_card
    have hprim_Z : (Nat.card (PrimPer (endOfInt a) p.1) : ℤ) = a - a ^ p.1 := by
      have h1 : ((a ^ p.1 - 1).natAbs : ℤ) = 1 - a ^ p.1 := by
        rw [← Int.natAbs_neg, neg_sub]; exact Int.natAbs_of_nonneg (by omega)
      have h2 : ((a ^ 1 - 1).natAbs : ℤ) = 1 - a := by
        rw [pow_one, ← Int.natAbs_neg, neg_sub]; exact Int.natAbs_of_nonneg (by omega)
      have h3 : (Nat.card (PrimPer (endOfInt a) p.1) : ℤ) + ((a ^ 1 - 1).natAbs : ℤ) =
          ((a ^ p.1 - 1).natAbs : ℤ) := by exact_mod_cast hdiff_card
      linarith
    have horb := circleOrbits_mul_card a p.1 p.2.pos
    have horb_Z : (p.1 : ℤ) * (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) = (p.1 : ℤ) * deltaInt p.1 a := by
      have h1 : (p.1 : ℤ) * (Nat.card (CircleOrbits a p.1 p.2.pos) : ℤ) =
          (Nat.card (PrimPer (endOfInt a) p.1) : ℤ) := by exact_mod_cast horb
      rw [h1, hprim_Z, hferm a]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) horb_Z
  refine ⟨hpos_case, hneg_case, fun a ha => ⟨?_, ?_⟩⟩
  · rw [hpos_case a ha, dvd_neg]
  · intro hpa
    rw [hpos_case a ha, dvd_neg]
    have hdiv_ap : (p.1 : ℤ) ^ 2 ∣ a ^ p.1 := by
      obtain ⟨k, rfl⟩ := hpa
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p.1 : ℤ) p.2.two_le) _
    constructor
    · rintro ⟨q, hq⟩
      have h1 := hferm a
      rw [hq] at h1
      have h2 : (p.1 : ℤ) ^ 2 ∣ a - a ^ p.1 := ⟨q, by rw [sq, mul_assoc]; exact h1.symm⟩
      have h3 : a = (a - a ^ p.1) + a ^ p.1 := by ring
      rw [h3]
      exact dvd_add h2 hdiv_ap
    · intro hp2a
      have hsub : (p.1 : ℤ) ^ 2 ∣ a - a ^ p.1 := dvd_sub hp2a hdiv_ap
      obtain ⟨q, hq⟩ := hsub
      refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) ?_⟩
      rw [hferm a, hq, sq, mul_assoc]

/-! ### Part 5: Deriving Addition vs. Multiplication as Crossing Loops on Wedged Roses `R_a ∨ R_b` -/

/-- Crossing walks of length `n` on the wedged rose `R_a ∨ R_b` that genuinely traverse
at least one petal of `R_a` and at least one petal of `R_b`. -/
abbrev CrossLoops (a b n : ℕ) :=
  {w : Fin n → Fin a ⊕ Fin b // (∃ i, (w i).isLeft) ∧ (∃ j, (w j).isRight)}

/-- **Theorem 11 — Exact Count of Crossing Walks (`|CrossLoops a b n| = (a+b)^n - a^n - b^n`):**
Gluing the basepoints of `R_a` and `R_b` creates exactly `(a+b)^n - a^n - b^n = -Δ_big(a,b)(n)`
crossing walks of length `n`. -/
theorem crossingLoops_card (a b : ℕ) {n : ℕ} (hn : 0 < n) :
    Fintype.card (CrossLoops a b n) = (a + b) ^ n - a ^ n - b ^ n := by
  classical
  let All := Fin n → Fin a ⊕ Fin b
  let S_left : Finset All := Finset.univ.filter fun w => ∀ i, (w i).isLeft
  let S_right : Finset All := Finset.univ.filter fun w => ∀ i, (w i).isRight
  let S_cross : Finset All := Finset.univ.filter fun w => (∃ i, (w i).isLeft) ∧ (∃ j, (w j).isRight)
  have hdisj_lr : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]
    intro w hwl hwr
    have hl := (Finset.mem_filter.mp hwl).2 ⟨0, hn⟩
    have hr := (Finset.mem_filter.mp hwr).2 ⟨0, hn⟩
    cases h : w ⟨0, hn⟩ <;> simp [h] at hl hr
  have hunion : S_cross ∪ (S_left ∪ S_right) = Finset.univ := by
    ext w
    simp only [S_cross, S_left, S_right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hl : ∃ i, (w i).isLeft
    · by_cases hr : ∃ j, (w j).isRight
      · exact Or.inl ⟨hl, hr⟩
      · push Not at hr
        refine Or.inr (Or.inl fun i => ?_)
        cases h : w i with
        | inl _ => rfl
        | inr _ => exact absurd (by simp [h]) (hr i)
    · push Not at hl
      refine Or.inr (Or.inr fun i => ?_)
      cases h : w i with
      | inl _ => exact absurd (by simp [h]) (hl i)
      | inr _ => rfl
  have hdisj_c : Disjoint S_cross (S_left ∪ S_right) := by
    rw [Finset.disjoint_left]
    intro w hwc hlr
    rcases (Finset.mem_filter.mp hwc).2 with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases Finset.mem_union.mp hlr with hwl | hwr
    · have := (Finset.mem_filter.mp hwl).2 j
      cases h : w j <;> simp [h] at hj this
    · have := (Finset.mem_filter.mp hwr).2 i
      cases h : w i <;> simp [h] at hi this
  have htotal : S_cross.card + (S_left.card + S_right.card) = (a + b) ^ n := by
    have h1 := Finset.card_union_of_disjoint hdisj_c
    rw [hunion, Finset.card_union_of_disjoint hdisj_lr, Finset.card_univ, Fintype.card_fun,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1.symm
  have hleft_card : S_left.card = a ^ n := by
    have hcard : S_left.card = Fintype.card (Fin n → Fin a) := by
      rw [← Finset.card_univ]
      symm
      refine Finset.card_bij (fun f _ => fun i => Sum.inl (f i)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
      · intro f₁ _ f₂ _ hEq; funext i; exact Sum.inl.inj (congrFun hEq i)
      · intro w hw
        have hall := (Finset.mem_filter.mp hw).2
        refine ⟨fun i => match h : w i with
            | Sum.inl x => x
            | Sum.inr _ => False.elim (by have := hall i; simp [h] at this),
          Finset.mem_univ _, funext fun i => ?_⟩
        cases h : w i with
        | inl x =>
          dsimp only
          split
          · rename_i x' hx'; exact congrArg Sum.inl (Sum.inl.inj (hx'.symm.trans h))
          · rename_i y' hy'; exact absurd (h.symm.trans hy') (by simp)
        | inr y => have := hall i; simp [h] at this
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  have hright_card : S_right.card = b ^ n := by
    have hcard : S_right.card = Fintype.card (Fin n → Fin b) := by
      rw [← Finset.card_univ]
      symm
      refine Finset.card_bij (fun f _ => fun i => Sum.inr (f i)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
      · intro f₁ _ f₂ _ hEq; funext i; exact Sum.inr.inj (congrFun hEq i)
      · intro w hw
        have hall := (Finset.mem_filter.mp hw).2
        refine ⟨fun i => match h : w i with
            | Sum.inr y => y
            | Sum.inl _ => False.elim (by have := hall i; simp [h] at this),
          Finset.mem_univ _, funext fun i => ?_⟩
        cases h : w i with
        | inr y =>
          dsimp only
          split
          · rename_i y' hy'; exact congrArg Sum.inr (Sum.inr.inj (hy'.symm.trans h))
          · rename_i x' hx'; exact absurd (h.symm.trans hx') (by simp)
        | inl x => have := hall i; simp [h] at this
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  have hcross_card : Fintype.card (CrossLoops a b n) = S_cross.card := by
    rw [Fintype.card_subtype]
  omega

/-- Cyclic rotation by `k` steps on length-`n` words. -/
def rotWord {α : Type*} {n : ℕ} (hn : 0 < n) (k : ℕ) (w : Fin n → α) : Fin n → α :=
  fun i => w ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩

lemma rotWord_add {α : Type*} {n : ℕ} (hn : 0 < n) (k₁ k₂ : ℕ) (w : Fin n → α) :
    rotWord hn k₂ (rotWord hn k₁ w) = rotWord hn (k₁ + k₂) w := by
  funext i
  simp only [rotWord]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.mod_add_mod, add_assoc, add_comm k₂ k₁]

lemma rotWord_zero {α : Type*} {n : ℕ} (hn : 0 < n) (w : Fin n → α) :
    rotWord hn 0 w = w := by
  funext i
  simp only [rotWord, add_zero, Nat.mod_eq_of_lt i.2, Fin.eta]

lemma rotWord_mod {α : Type*} {n : ℕ} (hn : 0 < n) (k : ℕ) (w : Fin n → α) :
    rotWord hn (k % n) w = rotWord hn k w := by
  funext i
  simp only [rotWord]
  congr 1
  apply Fin.ext
  exact Nat.add_mod_mod i.1 k n

/-- Cyclic rotation equivalence on `CrossLoops a b n`. -/
def crossOrbitSetoid (a b n : ℕ) (hn : 0 < n) : Setoid (CrossLoops a b n) where
  r w₁ w₂ := ∃ k : ℕ, k < n ∧ rotWord hn k w₁.1 = w₂.1
  iseqv :=
    { refl := fun w => ⟨0, hn, rotWord_zero hn w.1⟩
      symm := by
        rintro w₁ w₂ ⟨k, hk, h⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [rotWord_zero] at h; exact ⟨0, hn, by rw [rotWord_zero, h]⟩
        · refine ⟨n - k, by omega, ?_⟩
          rw [← h, rotWord_add, Nat.add_sub_cancel' hk.le, ← rotWord_mod, Nat.mod_self, rotWord_zero]
      trans := by
        rintro w₁ w₂ w₃ ⟨k₁, _, h1⟩ ⟨k₂, _, h2⟩
        refine ⟨(k₁ + k₂) % n, Nat.mod_lt _ hn, ?_⟩
        rw [rotWord_mod, ← rotWord_add, h1, h2] }

/-- Primitive (unbased) cyclic crossing loops of length `n` on `R_a ∨ R_b`. -/
def CrossOrbits (a b n : ℕ) (hn : 0 < n) := Quotient (crossOrbitSetoid a b n hn)

/-- **Theorem 12 — Exact Crossing-Loop Orbit Counts (`0`, `ab`, `abc`, and `δ_p(a)+δ_p(b)-δ_p(a+b)`):**
1. Length `1`: **zero** crossing loops (`IsEmpty`, invisible on the number line).
2. For **every prime `p`**, cyclic rotation acts **freely** on `CrossLoops a b p`, so the
   exact number of primitive crossing loops of length `p` is
   `((a + b)^p - a^p - b^p) / p = δ_p(a) + δ_p(b) - δ_p(a + b)`.
3. At `p = 2`: exact orbit count is **`a * b`**.
4. At `p = 3`: exact orbit count is **`a * b * (a + b)`**. -/
theorem crossingLoops_exact_orbits (a b : ℕ) :
    IsEmpty (CrossLoops a b 1) ∧
    (∀ p : Nat.Primes,
      (Nat.card (CrossOrbits a b p.1 p.2.pos) : ℤ) =
        deltaInt p.1 a + deltaInt p.1 b - deltaInt p.1 (a + b : ℤ)) ∧
    Nat.card (CrossOrbits a b 2 (by omega)) = a * b ∧
    Nat.card (CrossOrbits a b 3 (by omega)) = a * b * (a + b) := by
  classical
  have hempty : IsEmpty (CrossLoops a b 1) := ⟨fun ⟨w, ⟨i, hi⟩, ⟨j, hj⟩⟩ => by
    have hij : i = j := Subsingleton.elim i j
    rw [hij] at hi
    cases h : w j <;> simp [h] at hi hj⟩
  have hprime : ∀ p : Nat.Primes,
      p.1 * Nat.card (CrossOrbits a b p.1 p.2.pos) = (a + b) ^ p.1 - a ^ p.1 - b ^ p.1 := by
    intro p
    rw [← crossingLoops_card a b p.2.pos]
    have hfree : ∀ (w : CrossLoops a b p.1) (k : ℕ), 0 < k → k < p.1 →
        rotWord p.2.pos k w.1 ≠ w.1 := by
      intro w k hk0 hkp heq
      have hiter : ∀ m : ℕ, rotWord p.2.pos (m * k) w.1 = w.1 := fun m => by
        induction m with
        | zero => simp [rotWord_zero]
        | succ m ih => rw [Nat.succ_mul, ← rotWord_add, ih, heq]
      have hconst : ∀ i : Fin p.1, w.1 i = w.1 ⟨0, p.2.pos⟩ := by
        intro i
        have hk0Z : (k : ZMod p.1) ≠ 0 := by
          intro h0
          have hd := (ZMod.natCast_eq_zero_iff k p.1).mp h0
          have := Nat.le_of_dvd hk0 hd; omega
        let m : ℕ := ((i.1 : ZMod p.1) * (k : ZMod p.1)⁻¹).val
        have hmk : (m * k) % p.1 = i.1 := by
          have hcast : ((m * k : ℕ) : ZMod p.1) = (i.1 : ZMod p.1) := by
            push_cast
            simp only [m, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk0Z, mul_one]
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.2] at hval
          exact hval
        have h0 := congrFun (hiter m) ⟨0, p.2.pos⟩
        simp only [rotWord, zero_add] at h0
        have hfin : (⟨(m * k) % p.1, Nat.mod_lt _ p.2.pos⟩ : Fin p.1) = i := Fin.ext hmk
        rwa [hfin] at h0
      rcases w.2 with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      rw [hconst i] at hi
      rw [hconst j] at hj
      cases h : w.1 ⟨0, p.2.pos⟩
      · rw [h] at hj; simp at hj
      · rw [h] at hi; simp at hi
    refine card_quotient_of_uniform_fibers (crossOrbitSetoid a b p.1 p.2.pos) p.1 fun w0 => ?_
    have hrot_mem : ∀ k : ℕ,
        (∃ i, (rotWord p.2.pos k w0.1 i).isLeft) ∧
        (∃ j, (rotWord p.2.pos k w0.1 j).isRight) := fun k => by
      rcases w0.2 with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      let k' := (p.1 - k % p.1) % p.1
      have hshift : ∀ t : Fin p.1,
          ((t.1 + k') % p.1 + k) % p.1 = t.1 := fun t => by
        rw [Nat.mod_add_mod, add_assoc]
        have hkp : (k' + k) % p.1 = 0 := by
          dsimp only [k']
          rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
          have hlt : k % p.1 < p.1 := Nat.mod_lt k p.2.pos
          rw [Nat.sub_add_cancel hlt.le, Nat.mod_self]
        rw [Nat.add_mod, hkp, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt t.2]
      refine ⟨⟨⟨(i.1 + k') % p.1, Nat.mod_lt _ p.2.pos⟩, ?_⟩,
              ⟨⟨(j.1 + k') % p.1, Nat.mod_lt _ p.2.pos⟩, ?_⟩⟩
      · change (w0.1 ⟨((i.1 + k') % p.1 + k) % p.1, _⟩).isLeft
        rwa [show (⟨((i.1 + k') % p.1 + k) % p.1, Nat.mod_lt _ p.2.pos⟩ : Fin p.1) = i from
          Fin.ext (hshift i)]
      · change (w0.1 ⟨((j.1 + k') % p.1 + k) % p.1, _⟩).isRight
        rwa [show (⟨((j.1 + k') % p.1 + k) % p.1, Nat.mod_lt _ p.2.pos⟩ : Fin p.1) = j from
          Fin.ext (hshift j)]
    have hcard_eq : (Finset.univ.filter fun w : CrossLoops a b p.1 =>
        (crossOrbitSetoid a b p.1 p.2.pos).r w w0).card =
        (Finset.univ : Finset (Fin p.1)).card := by
      symm
      refine Finset.card_bij (fun k _ => ⟨rotWord p.2.pos k.1 w0.1, hrot_mem k.1⟩) ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (crossOrbitSetoid a b p.1 p.2.pos).symm ⟨k.1, k.2, rfl⟩
      · intro k₁ _ k₂ _ heq
        have hv : rotWord p.2.pos k₁.1 w0.1 = rotWord p.2.pos k₂.1 w0.1 := congrArg Subtype.val heq
        by_contra hne
        rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
        · have h1 : rotWord p.2.pos (k₂.1 - k₁.1) w0.1 = w0.1 := by
            have h2 := congrArg (rotWord p.2.pos (p.1 - k₁.1)) hv
            rw [rotWord_add, rotWord_add, Nat.add_sub_cancel' k₁.2.le, ← rotWord_mod,
              Nat.mod_self, rotWord_zero] at h2
            have h3 : (k₂.1 + (p.1 - k₁.1)) % p.1 = k₂.1 - k₁.1 := by
              rw [show k₂.1 + (p.1 - k₁.1) = p.1 + (k₂.1 - k₁.1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [← rotWord_mod, h3] at h2
            exact h2.symm
          exact hfree w0 (k₂.1 - k₁.1) (by omega) (by omega) h1
        · have h1 : rotWord p.2.pos (k₁.1 - k₂.1) w0.1 = w0.1 := by
            have h2 := congrArg (rotWord p.2.pos (p.1 - k₂.1)) hv.symm
            rw [rotWord_add, rotWord_add, Nat.add_sub_cancel' k₂.2.le, ← rotWord_mod,
              Nat.mod_self, rotWord_zero] at h2
            have h3 : (k₁.1 + (p.1 - k₂.1)) % p.1 = k₁.1 - k₂.1 := by
              rw [show k₁.1 + (p.1 - k₂.1) = p.1 + (k₁.1 - k₂.1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [← rotWord_mod, h3] at h2
            exact h2.symm
          exact hfree w0 (k₁.1 - k₂.1) (by omega) (by omega) h1
      · intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨k, hk, hEq⟩ := (crossOrbitSetoid a b p.1 p.2.pos).symm hw.2
        exact ⟨⟨k, hk⟩, Finset.mem_univ _, Subtype.ext hEq⟩
    simpa using hcard_eq
  have hdelta : ∀ p : Nat.Primes,
      (Nat.card (CrossOrbits a b p.1 p.2.pos) : ℤ) =
        deltaInt p.1 a + deltaInt p.1 b - deltaInt p.1 (a + b : ℤ) := by
    intro p
    have hferm : ∀ z : ℤ, (p.1 : ℤ) * deltaInt p.1 z = z - z ^ p.1 := fun z => by
      have h0 : ((z - z ^ p.1 : ℤ) : ZMod p.1) = 0 := by
        rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
      exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have hle : a ^ p.1 + b ^ p.1 ≤ (a + b) ^ p.1 := by
      rw [add_pow]
      have h0 : 0 ∈ Finset.range (p.1 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hp : p.1 ∈ Finset.range (p.1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hsub : ({0, p.1} : Finset ℕ) ⊆ Finset.range (p.1 + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset (f := fun k => a ^ k * b ^ (p.1 - k) * p.1.choose k) hsub
      rw [Finset.sum_pair p.2.ne_zero.symm] at hsum
      simpa [Nat.choose_zero_right, Nat.choose_self, add_comm] using hsum
    have hZ : (p.1 : ℤ) * (Nat.card (CrossOrbits a b p.1 p.2.pos) : ℤ) =
        ((a : ℤ) + b) ^ p.1 - (a : ℤ) ^ p.1 - (b : ℤ) ^ p.1 := by
      have h1 := hprime p
      have h2 : ((p.1 * Nat.card (CrossOrbits a b p.1 p.2.pos) : ℕ) : ℤ) =
          (((a + b) ^ p.1 - a ^ p.1 - b ^ p.1 : ℕ) : ℤ) := by exact_mod_cast h1
      have hsub1 : a ^ p.1 ≤ (a + b) ^ p.1 := Nat.pow_le_pow_left (Nat.le_add_right a b) p.1
      have hsub2 : b ^ p.1 ≤ (a + b) ^ p.1 - a ^ p.1 := by omega
      push_cast [Nat.cast_sub hsub2, Nat.cast_sub hsub1] at h2
      exact h2
    have hmul : (p.1 : ℤ) * (deltaInt p.1 a + deltaInt p.1 b - deltaInt p.1 (a + b : ℤ)) =
        ((a : ℤ) + b) ^ p.1 - (a : ℤ) ^ p.1 - (b : ℤ) ^ p.1 := by
      rw [mul_sub, mul_add, hferm, hferm, hferm]; ring
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) (hZ.trans hmul.symm)
  have h2 : Nat.card (CrossOrbits a b 2 (by omega)) = a * b := by
    have hZ : (2 : ℤ) * (Nat.card (CrossOrbits a b 2 (by omega)) : ℤ) = (2 : ℤ) * ((a * b : ℕ) : ℤ) := by
      have h1 := hdelta ⟨2, Nat.prime_two⟩
      have h2' : ((2 : ℕ) : ℤ) * (Nat.card (CrossOrbits a b 2 (by omega)) : ℤ) =
          ((a : ℤ) + b) ^ 2 - (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
        rw [h1]
        have hferm2 : ∀ z : ℤ, (2 : ℤ) * deltaInt 2 z = z - z ^ 2 := fun z => by
          have h0 : ((z - z ^ 2 : ℤ) : ZMod 2) = 0 := by
            rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
          exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        push_cast
        rw [mul_sub, mul_add, hferm2, hferm2, hferm2]; ring
      push_cast at h2' ⊢; linarith
    have hEq : (Nat.card (CrossOrbits a b 2 (by omega)) : ℤ) = ((a * b : ℕ) : ℤ) := by linarith
    exact_mod_cast hEq
  have h3 : Nat.card (CrossOrbits a b 3 (by omega)) = a * b * (a + b) := by
    have hZ : (3 : ℤ) * (Nat.card (CrossOrbits a b 3 (by omega)) : ℤ) =
        (3 : ℤ) * ((a * b * (a + b) : ℕ) : ℤ) := by
      have h1 := hdelta ⟨3, Nat.prime_three⟩
      have h2' : ((3 : ℕ) : ℤ) * (Nat.card (CrossOrbits a b 3 (by omega)) : ℤ) =
          ((a : ℤ) + b) ^ 3 - (a : ℤ) ^ 3 - (b : ℤ) ^ 3 := by
        rw [h1]
        have hferm3 : ∀ z : ℤ, (3 : ℤ) * deltaInt 3 z = z - z ^ 3 := fun z => by
          have h0 : ((z - z ^ 3 : ℤ) : ZMod 3) = 0 := by
            rw [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]
          exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
        push_cast
        rw [mul_sub, mul_add, hferm3, hferm3, hferm3]; ring
      push_cast at h2' ⊢; linarith
    have hEq : (Nat.card (CrossOrbits a b 3 (by omega)) : ℤ) = ((a * b * (a + b) : ℕ) : ℤ) := by linarith
    exact_mod_cast hEq
  exact ⟨hempty, hdelta, h2, h3⟩

/-- **Theorem 13 — Concrete Geometric Witness on Catalan's `2^3 + 1 = 3^2` (`8 + 1 = 9`):**
- `φ_8` collapses `S¹[2^3]` (`|ker ∩ S¹[2^∞]| = 8`) and is bijective on `S¹[3^∞]` (`|ker ∩ S¹[3^∞]| = 1`).
- `φ_9` collapses `S¹[3^2]` (`|ker ∩ S¹[3^∞]| = 9`) and is bijective on `S¹[2^∞]` (`|ker ∩ S¹[2^∞]| = 1`).
- Period-2 orbits jump from `28` (for `φ_8`) to `36` (for `φ_9`), matching the `8` crossing loops of length 2.
- Period-3 orbits jump from `168` (for `φ_8`) to `240` (for `φ_9`), matching the `72` crossing loops of length 3. -/
theorem catalan_circle_geometry :
    Nat.card ((endOfInt 8).hom.toAddMonoidHom.ker ⊓ pCircle ⟨2, Nat.prime_two⟩ : AddSubgroup S1) = 8 ∧
    Nat.card ((endOfInt 8).hom.toAddMonoidHom.ker ⊓ pCircle ⟨3, Nat.prime_three⟩ : AddSubgroup S1) = 1 ∧
    Nat.card ((endOfInt 9).hom.toAddMonoidHom.ker ⊓ pCircle ⟨2, Nat.prime_two⟩ : AddSubgroup S1) = 1 ∧
    Nat.card ((endOfInt 9).hom.toAddMonoidHom.ker ⊓ pCircle ⟨3, Nat.prime_three⟩ : AddSubgroup S1) = 9 ∧
    Nat.card (CircleOrbits 8 2 (by omega)) = 28 ∧
    Nat.card (CircleOrbits 9 2 (by omega)) = 36 ∧
    Nat.card (CircleOrbits 8 3 (by omega)) = 168 ∧
    Nat.card (CircleOrbits 9 3 (by omega)) = 240 ∧
    Nat.card (CrossOrbits 8 1 2 (by omega)) = 8 ∧
    Nat.card (CrossOrbits 8 1 3 (by omega)) = 72 := by
  have h8 := (circleEnd_p_kernel_valuation (a := 8) (by omega)).2.1
  have h9 := (circleEnd_p_kernel_valuation (a := 9) (by omega)).2.1
  have ho2 := (circleEnd_prime_orbits_eq_delta ⟨2, Nat.prime_two⟩).1
  have ho3 := (circleEnd_prime_orbits_eq_delta ⟨3, Nat.prime_three⟩).1
  have hc := crossingLoops_exact_orbits 8 1
  have hv82 : padicValNat 2 8 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, padicValNat.prime_pow]
  have hv83 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  have hv92 : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  have hv93 : padicValNat 3 9 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, padicValNat.prime_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hv82] using (h8 ⟨2, Nat.prime_two⟩).2
  · simpa [hv83] using (h8 ⟨3, Nat.prime_three⟩).2
  · simpa [hv92] using (h9 ⟨2, Nat.prime_two⟩).2
  · simpa [hv93] using (h9 ⟨3, Nat.prime_three⟩).2
  · have h := ho2 8 (by omega); norm_num [deltaInt] at h; exact_mod_cast h
  · have h := ho2 9 (by omega); norm_num [deltaInt] at h; exact_mod_cast h
  · have h := ho3 8 (by omega); norm_num [deltaInt] at h; exact_mod_cast h
  · have h := ho3 9 (by omega); norm_num [deltaInt] at h; exact_mod_cast h
  · simpa using hc.2.2.1
  · simpa using hc.2.2.2

#print axioms circleEnd_ringEquiv_int
#print axioms torsionEnd_continuous_iff_int
#print axioms primeProj_discontinuous
#print axioms circleEnd_lipschitz_exact
#print axioms circleEnd_ker_card
#print axioms prime_iff_simple_circle_kernel
#print axioms circleEnd_p_kernel_valuation
#print axioms circleEnd_lefschetz_eq_teich
#print axioms circleEnd_primPer_orbits
#print axioms circleEnd_prime_orbits_eq_delta
#print axioms crossingLoops_card
#print axioms crossingLoops_exact_orbits
#print axioms catalan_circle_geometry

end CircleIntegerGeometry
