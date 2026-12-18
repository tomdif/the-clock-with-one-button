import Recovery

/-! The scalar obstruction holds before and after taking expectations.
Use x and y for the effective scores including their common offset k - v.
The competing distribution may even depend on the prime and the coefficient. -/

open w357961 w357961.w911996 ClockWitness MeasureTheory
noncomputable section
namespace BranchContact
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y z : Ω → ℝ}

theorem meanCancel (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) (v : ℝ) :
    balance (∫ i, max (x i) (y i) + v ∂μ)
      (∫ i, max (y i) (z i) ∂μ) (∫ i, max (z i) (x i) ∂μ)
      (∫ i, max (max (x i) (y i)) (z i) ∂μ)
      (∫ i, max (max (x i + y i) (y i + z i)) (z i + x i) + v ∂μ) = 0 := by
  have a := (hx.sup hy).add (integrable_const v)
  have b := hy.sup hz
  have c := hz.sup hx
  have d := (hx.sup hy).sup hz
  have e := (((hx.add hy).sup (hy.add hz)).sup (hz.add hx)).add (integrable_const v)
  have eq : ((x ⊔ y) + (fun _ => v)) + (y ⊔ z) + (z ⊔ x) =
      ((x ⊔ y) ⊔ z) + ((((x+y) ⊔ (y+z)) ⊔ (z+x)) + (fun _ => v)) := by
    funext i
    change max (x i) (y i) + v + max (y i) (z i) + max (z i) (x i) =
      max (max (x i) (y i)) (z i) + (max (max (x i+y i) (y i+z i)) (z i+x i) + v)
    linarith only [fiveIdentity (x i) (y i) (z i)]
  have j := congrArg (fun f : Ω → ℝ => ∫ i, f i ∂μ) eq
  rw [integral_add' (a.add b) c,integral_add' a b,integral_add' d e] at j
  unfold balance
  exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr j)

/-- Any five predictions with the scalar cancellation law incur a fixed error
at the correct setting. This includes arbitrary mixtures by meanCancel. -/
theorem modelError (Z : v359527) (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0)
    {a b c d e ε : ℝ} (hcanc : balance a b c d e = 0)
    (ha : |a-Z.Δ p.val (v224196 coinX (height p n) coinY (height p n))| ≤ ε)
    (hb : |b-Z.Δ p.val (MixedPrice.test coinZ coinY n (height p n))| ≤ ε)
    (hc : |c-Z.Δ p.val (MixedPrice.test coinZ coinX n (height p n))| ≤ ε)
    (hd : |d-Z.Δ p.val (line coinX coinY coinZ n (height p n))| ≤ ε)
    (he : |e-Z.Δ p.val (plane coinX coinY coinZ n (height p n))| ≤ ε) : 13/6250 ≤ ε := by
  have e₁ := (abs_le.mp (stable ha hb hc hd he)).1
  have e₂ := hit (coins Z) p hn
  unfold score at e₂
  linarith only [e₁, e₂, hcanc]

end BranchContact
#print axioms BranchContact.meanCancel
#print axioms BranchContact.modelError
