import Recovery
import IntegerLine

/-! Discard all shifts except zero and even discard the names of the primes.
Only a conjunction over channels remains. -/
noncomputable section
open w357961 IntegerLine
namespace BranchContact

abbrev Report := ℤ → ℤ → Nat.Primes → ℝ

def Sound (Z : v359527) (w : Report) : Prop :=
  ∀ a b, a ≠ b → ∀ p, |w a b p - score Z p coinX coinY coinZ (b-a).natAbs 0| ≤ 1/400

def exactReport (Z : v359527) : Report :=
  fun a b p => score Z p coinX coinY coinZ (b-a).natAbs 0

theorem soundExact (Z : v359527) : Sound Z (exactReport Z) := by
  intro a b _ p
  simp [exactReport]

def linked (w : Report) (a b : ℤ) : Prop :=
  a ≠ b ∧ ∀ p, 77/10000 < w a b p

variable {Z : v359527} {w : Report} (hw : Sound Z w)
include hw

theorem channel {a b : ℤ} (hab : a ≠ b) (p : Nat.Primes) :
    77/10000 < w a b p ↔ ¬ p.val ∣ (b-a).natAbs := by
  have hn : (b-a).natAbs ≠ 0 := by omega
  have e := read (coins Z) p hn (k := 0) (w := w a b p) (by simpa only [Nat.cast_zero] using hw a b hab p)
  rw [e]
  constructor
  · intro h r
    exact (p.2.factorization_pos_of_dvd hn r).ne h
  · intro h
    exact (Nat.factorization_eq_zero_of_not_dvd h).symm

theorem bounded {a b : ℤ} {N : ℕ} (limit : (b-a).natAbs ≤ N) :
    (a ≠ b ∧ ∀ p : Nat.Primes, p.val ≤ N → 77/10000 < w a b p) ↔ Adj a b := by
  constructor
  · rintro ⟨hab,all⟩
    have m : (b-a).natAbs = 1 := by
      by_contra ne
      obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
      let q : Nat.Primes := ⟨p,hp⟩
      exact (channel hw hab q).mp (all q ((Nat.le_of_dvd (by omega) d).trans limit)) d
    unfold Adj
    omega
  · intro h
    unfold Adj at h
    have hab : a ≠ b := by omega
    refine ⟨hab, fun p _ => (channel hw hab p).mpr ?_⟩
    rw [show (b-a).natAbs = 1 by omega]
    exact p.2.not_dvd_one

theorem neighbors (a b : ℤ) : linked w a b ↔ Adj a b := by
  constructor
  · rintro ⟨hab,all⟩
    exact (bounded hw (a:=a) (b:=b) le_rfl).mp ⟨hab,fun p _ => all p⟩
  · intro e
    refine ⟨(by unfold Adj at e; omega),fun p => ?_⟩
    exact ((bounded hw (a:=a) (b:=b) (le_max_left _ p.val)).mpr e).2 p (le_max_right _ _)

theorem original : Nonempty (Chart (linked w) 0 1) :=
  ⟨⟨Equiv.refl ℤ,rfl,rfl,neighbors hw⟩⟩

theorem ordinary (A : Chart (linked w) 0 1) (a b : ℤ) :
    A.add a b = a+b ∧ A.mul a b = a*b := by
  let B : Chart (linked w) 0 1 := ⟨Equiv.refl ℤ,rfl,rfl,neighbors hw⟩
  rw [IntegerLine.unique A B]
  exact ⟨rfl,rfl⟩

end BranchContact
#print axioms BranchContact.channel
#print axioms BranchContact.bounded
#print axioms BranchContact.neighbors
#print axioms BranchContact.ordinary
