import Recursion

/-! This part uses only relations on an unknown point set. A maximal
comparison at each anchor determines a complete multipartite graph. -/
open IntegerLine
noncomputable section
namespace Incidence

variable {S I B : Type*}

def best [Preorder B] (v : S → S → B) (x y : S) : Prop :=
  x ≠ y ∧ ∀ z, x ≠ z → v x z ≤ v x y

def fits (E : S → S → Prop) (k : ℕ) : Prop :=
  ∃ f : Fin k → S, ∀ i j, i ≠ j → E (f i) (f j)

def capacity (E : S → S → Prop) (k : ℕ) : Prop :=
  fits E k ∧ ¬ fits E (k+1)

def adjacent (E : I → S → S → Prop) (x y : S) : Prop := ∀ i, E i x y

/-- This predicate describes the conclusion of the arithmetic bridge.
The definitions of fits, capacity and adjacent use neither coordinate. -/
def represents (E : I → S → S → Prop) (e : ℤ ≃ S) (p : I → Nat.Primes) :=
  ∀ i (a b : ℤ), E i (e a) (e b) ↔ (a : ZMod (p i).val) ≠ (b : ZMod (p i).val)

variable {E : I → S → S → Prop} {e : ℤ ≃ S} {p : I → Nat.Primes}

theorem count (g : represents E e p) (i : I) (k : ℕ) :
    fits (E i) k ↔ k ≤ (p i).val := by
  let q := (p i).val
  have : NeZero q := ⟨(p i).2.ne_zero⟩
  constructor
  · rintro ⟨f,hf⟩
    let r : Fin k → ZMod q := fun a => (e.symm (f a) : ℤ)
    have inj : Function.Injective r := by
      intro a b eq
      by_contra ne
      have h : E i (e (e.symm (f a))) (e (e.symm (f b))) := by simpa using hf a b ne
      exact ((g i _ _).mp h) eq
    have card := Fintype.card_le_of_injective r inj
    simpa only [Fintype.card_fin,ZMod.card] using card
  · intro bound
    refine ⟨fun j => e j.val, ?_⟩
    intro a b ne
    rw [g, Int.cast_natCast, Int.cast_natCast]
    intro eq
    have w := congrArg (fun x : ZMod q => x.val) eq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.isLt bound),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt bound)] at w
    exact ne (Fin.ext w)

theorem primeRecovered (g : represents E e p) (i : I) (k : ℕ) :
    capacity (E i) k ↔ k = (p i).val := by
  rw [capacity,count g,count g]
  omega

theorem primeUnique {p' : I → Nat.Primes} {e' : ℤ ≃ S} (g : represents E e p)
    (g' : represents E e' p') : p = p' := by
  funext i
  apply Subtype.ext
  exact (primeRecovered g' i _).mp ((primeRecovered g i _).mpr rfl)

theorem edges (g : represents E e p) (all : Function.Surjective p) (a b : ℤ) :
    adjacent E (e a) (e b) ↔ Adj a b := by
  unfold represents at g
  unfold adjacent
  simp only [g, ne_eq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd]
  constructor
  · intro h
    have eq : (b-a).natAbs = 1 := by
      by_contra bad
      obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd bad
      obtain ⟨i,hi⟩ := all ⟨q,hq⟩
      have v := h i
      rw [hi] at v
      exact v hdiv
    unfold Adj
    omega
  · intro h i
    unfold Adj at h
    rw [show (b-a).natAbs = 1 by omega]
    exact (p i).2.not_dvd_one

def decoded (g : represents E e p) (all : Function.Surjective p) :
    Chart (adjacent E) (e 0) (e 1) := ⟨e,rfl,rfl,edges g all⟩

theorem numberingUnique {p' : I → Nat.Primes} {e' : ℤ ≃ S} (g : represents E e p)
    (all : Function.Surjective p) (g' : represents E e' p')
    (z : e 0 = e' 0) (u : e 1 = e' 1) : e = e' := by
  have w := primeUnique g g'
  subst p'
  let D : Chart (adjacent E) (e 0) (e 1) := ⟨e',z.symm,u.symm,edges g' all⟩
  exact congrArg Chart.point (IntegerLine.unique (decoded g all) D)

theorem unnumbered (g : represents E e p) (all : Function.Surjective p) :
    ∃! A : Chart (adjacent E) (e 0) (e 1),
      Laws A.next (e 0) A.add A.mul ∧
      ∀ plus times, Laws A.next (e 0) plus times → plus = A.add ∧ times = A.mul :=
  ⟨decoded g all,⟨laws _, fun _ _ h => uniqueLaws _ h⟩,fun B _ => IntegerLine.unique B _⟩

end Incidence
#print axioms Incidence.primeRecovered
#print axioms Incidence.primeUnique
#print axioms Incidence.edges
#print axioms Incidence.numberingUnique
#print axioms Incidence.unnumbered
