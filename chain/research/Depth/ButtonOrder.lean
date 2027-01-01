import ButtonDepth

/-! The neighbour predicate itself uses no length comparison, winner search,
offset scan, or numerical threshold. The proof uses the measured geometry. -/
noncomputable section
open w357961 v556251 v747052.Sub BranchContact ClockWitness Incidence
namespace PartitionTransport.Button

def unchanged {L : Type*} [Lattice L] (H A B U V W : L) : Prop :=
  transfer H A B W V = U

variable {Z : v359527} {p : Nat.Primes} (D : Z.v349236 p.val)
  {x y z u : Mark} {s : ℝ}

def pass (A B : Space D) : Prop :=
  unchanged (horizon D) A B (row (upper D coinX coinY coinZ))
    (col (upper D coinX coinY coinZ)) (row (lower D coinX coinY coinZ))

theorem unit {a b : ℤ} (ne : a ≠ b) :
    pass D (direction D a) (direction D b) ↔ ¬ p.val ∣ (b-a).natAbs := by
  constructor
  · intro h d
    have le := (separate D ne).2 d
    unfold pass unchanged at h
    rw [probe,h,size,D.R.T.w616425,ENNReal.toReal_zero] at le
    norm_num at le
  · intro nd
    have q : padicValInt p.val (b-a) = 0 := by
      simp [padicValInt,← Nat.factorization_def _ p.2,
        Nat.factorization_eq_zero_of_not_dvd nd]
    have eq : Matrix.of (fun (_ : Unit) (_ : Unit) => b-a) =
        (b-a) • (1 : Matrix Unit Unit ℤ) := by ext i j; cases i; cases j; simp
    have hu := D.R.T.w455080 _ (upper_mem D (coins Z))
    rw [pass,unchanged,horizon,direction,direction,transfer_eq,imageJoin,times,v345744,eq,
      D.w391798 p.2 _ hu _ (sub_ne_zero.mpr (Ne.symm ne)),q,Nat.cast_zero,w033000 hu,
      sup_eq_right.mpr (show lower D coinX coinY coinZ ≤ upper D coinX coinY coinZ from inside)]

theorem chain (data : ∀ q : Nat.Primes, Z.v349236 q.val) {a b : ℤ} (ne : a ≠ b) :
    (∀ p : Nat.Primes, pass (data p) (direction (data p) a) (direction (data p) b)) ↔
      (b-a).natAbs = 1 := by
  simp_rw [unit _ ne]
  constructor
  · intro h
    by_contra bad
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd bad
    exact h ⟨q,hq⟩ d
  · intro h q
    rw [h]
    exact q.2.not_dvd_one

/-- Up to the chosen depth, the order of the measurements is exactly
the order of the valuations. The larger valuation can be arbitrarily high. -/
theorem more {H : ℕ} (hH : 0 < H) (h : Tripod Z x y z u (125*H))
    {a b c d : ℤ} (ab : a ≠ b) (cd : c ≠ d)
    (lt : (b-a).natAbs.factorization p.val ≤ H) :
    (b-a).natAbs.factorization p.val < (d-c).natAbs.factorization p.val ↔
      probe D x y z a b + 1/200 ≤ probe D x y z c d := by
  rw [probe_eq D h ab,probe_eq D h cd]
  constructor
  · intro g
    refine (steps D hH h (Nat.cast_nonneg _) (Nat.cast_le.mpr lt)).trans ?_
    apply ordered D h
    exact_mod_cast Nat.succ_le_of_lt g
  · intro g
    by_contra! bad
    have w := ordered D h (Nat.cast_le.mpr bad)
    linarith only [w,g]

theorem robust {H : ℕ} (hH : 0 < H) (h : Tripod Z x y z u (125*H))
    {a b c d : ℤ} (ab : a ≠ b) (cd : c ≠ d)
    (lt : (b-a).natAbs.factorization p.val ≤ H)
    {v w : ℝ} (hv : |v-probe D x y z a b| < 1/800)
    (hw : |w-probe D x y z c d| < 1/800) :
    (b-a).natAbs.factorization p.val < (d-c).natAbs.factorization p.val ↔
      v + 1/400 < w := by
  constructor
  · intro g
    linarith only [(more D hH h ab cd lt).mp g,(abs_lt.mp hv).2,(abs_lt.mp hw).1]
  · intro g
    by_contra! bad
    have e : probe D x y z c d ≤ probe D x y z a b := by
      rw [probe_eq D h ab,probe_eq D h cd]
      exact ordered D h (Nat.cast_le.mpr bad)
    linarith only [e,g,(abs_lt.mp hv).1,(abs_lt.mp hw).2]

#print axioms PartitionTransport.Button.unit
#print axioms PartitionTransport.Button.chain
#print axioms PartitionTransport.Button.more
#print axioms PartitionTransport.Button.robust
end PartitionTransport.Button
