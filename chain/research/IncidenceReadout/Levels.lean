import Shadows

/-! Each atom determines a tower by order alone. The first separation
between two points in that tower detects the prime exponent. -/
noncomputable section
open IntegerLine
namespace Incidence

variable {S : Type*} {G : S → S → Prop} {e : ℤ ≃ S}

/-- Strict refinement along a single atom, without introducing a second atom. -/
def finer (G A P Q : S → S → Prop) : Prop :=
  invariantTest G Q ∧ P < Q ∧ ∀ B, atom G B → B ≤ Q → B = A

def level (G A : S → S → Prop) : ℕ → (S → S → Prop) → Prop
  | 0, Q => Q = ⊥
  | k+1, Q => ∃ P, level G A k P ∧ IsLeast {U | finer G A P U} Q

def sameAt (G A : S → S → Prop) (k : ℕ) (x y : S) :=
  ∃ Q, level G A k Q ∧ ¬ Q x y

def lastTogether (G A : S → S → Prop) (k : ℕ) (x y : S) :=
  sameAt G A k x y ∧ ¬ sameAt G A (k+1) x y

theorem refine_once (line : ∀ a b, G (e a) (e b) ↔ Adj a b) (p : Nat.Primes) (k : ℕ) :
    IsLeast {U | finer G (residue e p.val) (residue e (p.val^k)) U}
      (residue e (p.val^(k+1))) := by
  constructor
  · refine ⟨(invariant_iff line).mpr ⟨_,rfl⟩,?_,?_⟩
    · apply lt_of_le_of_ne
      · exact (residue_le _ _ _).mpr (pow_dvd_pow _ k.le_succ)
      · intro eq
        exact (pow_lt_pow_right₀ p.2.one_lt k.lt_succ_self).ne (residue_inj e eq)
    · intro B h d
      obtain ⟨r,rfl⟩ := (atom_iff line).mp h
      have rp := r.2.dvd_of_dvd_pow ((residue_le _ _ _).mp d)
      have eq := ((Nat.dvd_prime p.2).mp rp).resolve_left r.2.ne_one
      rw [eq]
  · rintro Q ⟨hi,hlt,unique⟩
    obtain ⟨n,rfl⟩ := (invariant_iff line).mp hi
    obtain ⟨t,ht⟩ := (residue_le _ _ _).mp hlt.le
    have ne : t ≠ 1 := by
      intro bad
      rw [bad,mul_one] at ht
      exact hlt.ne (congrArg (residue e) ht.symm)
    obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd ne
    have rn : r ∣ n := ht.symm ▸ dvd_mul_of_dvd_right d _
    have req := residue_inj e (unique (residue e r)
      ((atom_iff line).mpr ⟨⟨r,hr⟩,rfl⟩) ((residue_le _ _ _).mpr rn))
    rw [residue_le, ht, pow_succ]
    rw [req] at d
    exact Nat.mul_dvd_mul_left _ d

theorem level_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) (p : Nat.Primes) (k : ℕ)
    (Q : S → S → Prop) :
    level G (residue e p.val) k Q ↔ Q = residue e (p.val^k) := by
  induction k generalizing Q with
  | zero =>
    have empty : residue e 1 = ⊥ := by
      funext x y
      exact propext ⟨fun h => h (Subsingleton.elim _ _),fun h => False.elim h⟩
    rw [level,pow_zero,empty]
  | succ k ih =>
    have L := refine_once line p k
    rw [level]
    constructor
    · rintro ⟨P,h,hq⟩
      rw [(ih P).mp h] at hq
      exact hq.unique L
    · rintro rfl
      exact ⟨_,(ih _).mpr rfl,L⟩

theorem together_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) (p : Nat.Primes)
    (a b : ℤ) (k : ℕ) :
    sameAt G (residue e p.val) k (e a) (e b) ↔ p.val^k ∣ (b-a).natAbs := by
  constructor
  · rintro ⟨Q,h,d⟩
    rwa [(level_iff line p k _).mp h, residue_iff,not_not] at d
  · intro d
    exact ⟨_,(level_iff line p k _).mpr rfl,fun h => ((residue_iff e _ _ _).mp h) d⟩

theorem exponent_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) (p : Nat.Primes)
    {a b : ℤ} (hne : a ≠ b) (k : ℕ) :
    lastTogether G (residue e p.val) k (e a) (e b) ↔
      k = (b-a).natAbs.factorization p.val := by
  have nz : (b-a).natAbs ≠ 0 := by omega
  rw [lastTogether,together_iff line,together_iff line,
    p.2.pow_dvd_iff_le_factorization nz,p.2.pow_dvd_iff_le_factorization nz]
  omega

end Incidence
#print axioms Incidence.refine_once
#print axioms Incidence.level_iff
#print axioms Incidence.together_iff
#print axioms Incidence.exponent_iff
