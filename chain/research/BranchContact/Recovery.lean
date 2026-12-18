import Center
import Change
import Edges
import Scale

/-! A common classification for all developed geometries, with deterministic error. -/
open w357961 w357961.w911996 ClockWitness
noncomputable section
namespace BranchContact

abbrev height (p : Nat.Primes) (n : ℕ) := n.factorization p.val

theorem height_eq (p : Nat.Primes) (n : ℕ) : nu p n = (height p n : ℝ) := by
  simp [nu, height, padicValInt, Nat.factorization_def n p.2]

theorem integer_gap {k v : ℕ} (h : k ≠ v) : 1 ≤ |(k:ℝ) - v| := by
  rcases lt_or_gt_of_ne h with a|a
  · have e : (k:ℝ)+1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt a
    linarith [neg_le_abs ((k:ℝ)-v)]
  · have e : (v:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt a
    linarith [le_abs_self ((k:ℝ)-v)]

variable {Z : v359527} {x y z u : Mark} (h : Tripod Z x y z u (1/20))
  (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0)

include h hn

theorem hit : 13/1250 ≤ score Z p x y z n (height p n) := by
  rw [translation h p hn, height_eq, sub_self]
  linarith only [center h p]

theorem miss {k : ℕ} (hk : k ≠ height p n) : score Z p x y z n k ≤ 1/200 := by
  rw [translation h p hn, height_eq]
  linarith only [away h p _ (integer_gap hk)]

theorem read {k : ℕ} {w : ℝ} (hw : |w - score Z p x y z n k| ≤ 1/400) :
    77/10000 < w ↔ k = height p n := by
  constructor
  · intro hit'
    by_contra a
    linarith only [hit', (abs_le.mp hw).2, miss h p hn a]
  · rintro rfl
    linarith only [(abs_le.mp hw).1, hit h p hn]

/-- No independence or common sign assumption on the five errors. -/
theorem fiveReadings (k : ℕ) {a b c d e : ℝ}
    (ha : |a-Z.Δ p.val (v224196 x k y k)| ≤ 1/2000)
    (hb : |b-Z.Δ p.val (MixedPrice.test z y n k)| ≤ 1/2000)
    (hc : |c-Z.Δ p.val (MixedPrice.test z x n k)| ≤ 1/2000)
    (hd : |d-Z.Δ p.val (line x y z n k)| ≤ 1/2000)
    (he : |e-Z.Δ p.val (plane x y z n k)| ≤ 1/2000) :
    77/10000 < balance a b c d e ↔ k = height p n := by
  apply read h p hn
  unfold score
  linarith only [stable ha hb hc hd he]

omit h hn in
theorem identify {Z' : v359527} {x' y' z' u' : Mark} {m : ℕ}
    (g : Tripod Z x y z u (1/20)) (g' : Tripod Z' x' y' z' u' (1/20))
    (nz : n ≠ 0) (mz : m ≠ 0)
    (w : Nat.Primes → ℕ → ℝ)
    (hn' : ∀ p k, |w p k - score Z p x y z n k| ≤ 1/400)
    (hm' : ∀ p k, |w p k - score Z' p x' y' z' m k| ≤ 1/400) : n = m := by
  refine Nat.eq_of_factorization_eq nz mz (fun q => ?_)
  by_cases hq : q.Prime
  · let r : Nat.Primes := ⟨q,hq⟩
    exact (read g' r mz (hm' r (height r n))).mp
      ((read g r nz (hn' r (height r n))).mpr rfl)
  · rw [Nat.factorization_eq_zero_of_not_prime n hq, Nat.factorization_eq_zero_of_not_prime m hq]

omit h hn in
theorem calibrated (Z : v359527) (r : Nat.Primes) (a : ℕ) (ha : a ≠ 0) (k : ℕ) :
    77/10000 < score Z r coinX coinY coinZ a k ↔ k = a.factorization r.val :=
  read (coins Z) r ha (by rw [sub_self,abs_zero]; norm_num)

omit h hn in
theorem fromInput (m : v827334) :
    ∃ W : v359527, ∀ (r : Nat.Primes) (a : ℕ), a ≠ 0 → ∀ k : ℕ,
      77/10000 < score W r coinX coinY coinZ a k ↔ k = a.factorization r.val := by
  obtain ⟨W,_⟩ := MixedPrice.from_input m
  exact ⟨W, calibrated W⟩

end BranchContact
#print axioms BranchContact.hit
#print axioms BranchContact.miss
#print axioms BranchContact.read
#print axioms BranchContact.fiveReadings
#print axioms BranchContact.identify
#print axioms BranchContact.calibrated
#print axioms BranchContact.fromInput
