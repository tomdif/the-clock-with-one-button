import Doubling
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Isometry

/-! The arithmetic carried by the infinite chain. Sections are grouped by the original module names. The graph argument is independent of the geometric construction. -/

-- IntegerLine
section

/-! Classification of an unnumbered connected, infinite, two-regular simple graph.
An ordered edge fixes the coordinates and both integer operations. -/
noncomputable section
namespace IntegerLine

variable {S : Type*}

/-- The last field says that a nonempty subset closed under taking neighbors
is the whole set. This is ordinary graph connectedness. -/
structure Chain (E : S → S → Prop) : Prop where
  symm : ∀ ⦃x y⦄, E x y → E y x
  simple : ∀ x, ¬ E x x
  two : ∀ x, ∃ y z, y ≠ z ∧ ∀ w, E x w ↔ w = y ∨ w = z
  connected : ∀ A : Set S, A.Nonempty → (∀ x ∈ A, ∀ y, E x y → y ∈ A) → A = Set.univ

def Adj (i j : ℤ) : Prop := j = i-1 ∨ j = i+1

variable {E : S → S → Prop} (G : Chain E)

namespace Chain

include G in
theorem covers {x y z : S} (hy : E x y) (hz : E x z) (hne : y ≠ z) (w : S) :
    E x w ↔ w = y ∨ w = z := by
  obtain ⟨a,b,_,ha⟩ := G.two x
  rw [ha] at hy hz ⊢
  rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> first
    | exact Iff.rfl
    | exact or_comm
    | contradiction

include G in
private theorem other {x y : S} (h : E x y) : ∃ z, E y z ∧ z ≠ x := by
  obtain ⟨a,b,hab,ha⟩ := G.two y
  rcases (ha x).mp (G.symm h) with rfl|rfl
  · exact ⟨b,(ha _).mpr (.inr rfl),hab.symm⟩
  · exact ⟨a,(ha _).mpr (.inl rfl),hab⟩

private def advance (x y : S) : S := by
  classical
  exact if h : E x y then (G.other h).choose else x

private def path (x y : S) : ℕ → S
  | 0 => x
  | 1 => y
  | n+2 => G.advance (path x y n) (path x y (n+1))

private theorem next {x y : S} (h : E x y) (n : ℕ) :
    E (G.path x y n) (G.path x y (n+1)) ∧ G.path x y (n+2) ≠ G.path x y n := by
  have ext (m : ℕ) (e : E (G.path x y m) (G.path x y (m+1))) :
      E (G.path x y (m+1)) (G.path x y (m+2)) ∧ G.path x y (m+2) ≠ G.path x y m := by
    rw [path, advance, dite_eq_left e]
    exact (G.other e).choose_spec
  have all (m : ℕ) : E (G.path x y m) (G.path x y (m+1)) := by
    induction m with
    | zero => exact h
    | succ m ih => exact (ext m ih).1
  exact ⟨all n, (ext n (all n)).2⟩

def walk (x y : S) : ℤ → S
  | .ofNat n => G.path x y n
  | .negSucc n => G.path y x (n+2)

private theorem forward (x y : S) (n : ℕ) : G.walk x y n = G.path x y n := rfl
private theorem backward (x y : S) (n : ℕ) : G.walk x y (1-(n:ℤ)) = G.path y x n := by
  rcases n with _ | _ | n <;> rfl

private theorem three {x y : S} (h : E x y) (i : ℤ) :
    E (G.walk x y i) (G.walk x y (i+1)) ∧ G.walk x y (i+2) ≠ G.walk x y i := by
  rcases le_total 0 i with a|a
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
    rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega, show (n:ℤ)+2 = ((n+2:ℕ):ℤ) by omega,
      forward, forward, forward]
    exact G.next h n
  · by_cases b : i = 0
    · subst i
      exact G.next h 0
    obtain ⟨n,e⟩ : ∃ n : ℕ, i = 1-((n+2:ℕ):ℤ) := ⟨(-i-1).toNat,by omega⟩
    rw [show i+2 = 1-(n:ℤ) by omega, show i+1 = 1-((n+1:ℕ):ℤ) by omega, e,
      backward, backward, backward]
    exact ⟨G.symm (G.next (G.symm h) (n+1)).1, (G.next (G.symm h) n).2.symm⟩

private theorem localRule {x y : S} (h : E x y) (i : ℤ) (a : S) :
    E (G.walk x y i) a ↔ a = G.walk x y (i-1) ∨ a = G.walk x y (i+1) := by
  have b := G.three h (i-1)
  rw [sub_add_cancel, show i-1+2 = i+1 by omega] at b
  exact G.covers (G.symm b.1) (G.three h i).1 b.2.symm a

private theorem onto {x y : S} (h : E x y) : Function.Surjective (G.walk x y) := by
  rw [← Set.range_eq_univ]
  apply G.connected (Set.range (G.walk x y)) ⟨_,0,rfl⟩
  rintro _ ⟨i,rfl⟩ a ha
  rcases (G.localRule h i a).mp ha with rfl|rfl <;> exact Set.mem_range_self _

/-- A return along a different edge encloses a finite connected component.
Returning along the same edge gives a shorter return. -/
private theorem faithful [Infinite S] {x y : S} (h : E x y) :
    Function.Injective (G.walk x y) := by
  let f := G.walk x y
  have noReturn (d : ℕ) (a b : ℤ) (hd : (b-a).toNat = d) (hlt : a < b) : f a ≠ f b := by
    induction d using Nat.strong_induction_on generalizing a b with
    | h d ih =>
      intro he
      have L : E (f a) (f (a+1)) := (G.three h a).1
      have R : E (f a) (f (b-1)) := by
        rw [he]
        exact (G.localRule h b _).mpr (.inl rfl)
      have sep : f (a+1) ≠ f (b-1) := by
        by_cases hs : b = a+1
        · subst b
          rw [← he] at L
          exact (G.simple _ L).elim
        by_cases ht : b = a+2
        · subst b
          exact ((G.three h a).2 he.symm).elim
        exact ih (b-1-(a+1)).toNat (by omega) _ _ rfl (by omega)
      let A := f '' Set.Icc a b
      have left {z : S} (hz : E (f a) z) : z ∈ A := by
        rcases (G.covers L R sep z).mp hz with rfl|rfl
        · exact ⟨a+1,⟨by omega,by omega⟩,rfl⟩
        · exact ⟨b-1,⟨by omega,by omega⟩,rfl⟩
      have whole : A = Set.univ := by
        apply G.connected A ⟨_,a,⟨le_rfl,hlt.le⟩,rfl⟩
        rintro _ ⟨i,⟨ha,hb⟩,rfl⟩ z hz
        by_cases ia : i = a
        · subst i
          exact left hz
        by_cases ib : i = b
        · subst i
          apply left
          rw [he]
          exact hz
        rcases (G.localRule h i _).mp hz with rfl|rfl
        · exact ⟨i-1,⟨by omega, by omega⟩,rfl⟩
        · exact ⟨i+1,⟨by omega, by omega⟩,rfl⟩
      have fin : A.Finite := (Set.finite_Icc a b).image f
      rw [whole] at fin
      exact Set.infinite_univ fin
  intro i j e
  rcases lt_trichotomy i j with hlt|eq|hgt
  · exact (noReturn _ i j rfl hlt e).elim
  · exact eq
  · exact (noReturn _ j i rfl hgt e.symm).elim

end Chain

structure Chart (E : S → S → Prop) (x y : S) where
  point : ℤ ≃ S
  zero : point 0 = x
  one : point 1 = y
  edge : ∀ i j, E (point i) (point j) ↔ Adj i j

variable {x y : S}

def Chart.add (A : Chart E x y) (a b : S) : S :=
  A.point (A.point.symm a + A.point.symm b)

def Chart.mul (A : Chart E x y) (a b : S) : S :=
  A.point (A.point.symm a * A.point.symm b)

theorem coordinate [Infinite S] (G : Chain E) (h : E x y) : Nonempty (Chart E x y) := by
  let e := Equiv.ofBijective (G.walk x y) ⟨G.faithful h, G.onto h⟩
  refine ⟨⟨e, rfl, rfl, ?_⟩⟩
  intro i j
  change E (G.walk x y i) (G.walk x y j) ↔ _
  rw [G.localRule h, (G.faithful h).eq_iff, (G.faithful h).eq_iff]
  rfl

theorem rigid {f : ℤ → ℤ} (hin : Function.Injective f)
    (edge : ∀ i, Adj (f i) (f (i+1))) (hz : f 0 = 0) (ho : f 1 = 1) (i : ℤ) : f i = i := by
  have recu (k : ℤ) : f (k-1) + f (k+1) = 2 * f k := by
    have l := edge (k-1)
    rw [sub_add_cancel] at l
    have r := edge k
    have ne : f (k-1) ≠ f (k+1) := hin.ne (by omega)
    unfold Adj at l r
    omega
  have step (k : ℤ) : f (k+1) = f k + 1 := by
    induction k using Int.inductionOn' (b := 0) with
    | zero => simpa [hz] using ho
    | succ k _ ih =>
      have e := recu (k+1)
      rw [add_sub_cancel_right] at e
      omega
    | pred k _ ih =>
      rw [sub_add_cancel]
      have e := recu k
      omega
  induction i using Int.inductionOn' (b := 0) with
  | zero => exact hz
  | succ k _ ih => rw [step, ih]
  | pred k _ ih =>
    have e := step (k-1)
    rw [sub_add_cancel] at e
    omega

theorem unique (A B : Chart E x y) : A = B := by
  have e : A.point = B.point := by
    let f := A.point.trans B.point.symm
    have step (i : ℤ) : Adj (f i) (f (i+1)) := by
      rw [← B.edge]
      simp only [f,Equiv.trans_apply,Equiv.apply_symm_apply]
      exact (A.edge _ _).mpr (.inr rfl)
    have hz : f 0 = 0 := by simp [f, A.zero, ← B.zero]
    have ho : f 1 = 1 := by simp [f, A.one, ← B.one]
    ext i
    exact B.point.symm.injective (by
      rw [Equiv.symm_apply_apply]
      exact rigid f.injective step hz ho i)
  cases A
  cases B
  cases e
  rfl

theorem arithmetic (A B : Chart E x y) : A.add = B.add ∧ A.mul = B.mul := by
  rw [unique A B]
  exact ⟨rfl,rfl⟩

end IntegerLine
#print axioms IntegerLine.coordinate
#print axioms IntegerLine.unique
#print axioms IntegerLine.arithmetic
end
end

-- Recursion
section
noncomputable section
namespace IntegerLine

variable {S : Type*} {E : S → S → Prop} {o e : S} (A : Chart E o e)

def Chart.next (C : Chart E o e) (a : S) := C.point (C.point.symm a + 1)

structure Laws (next : S → S) (o : S) (plus times : S → S → S) : Prop where
  addZero : ∀ a, plus a o = a
  addNext : ∀ a b, plus a (next b) = next (plus a b)
  mulZero : ∀ a, times a o = o
  mulNext : ∀ a b, times a (next b) = plus (times a b) a

theorem laws : Laws A.next o A.add A.mul := by
  have h : A.point.symm o = 0 := A.point.symm_apply_eq.mpr A.zero.symm
  constructor
  · intro a
    simp [Chart.add,h]
  · intro a b
    simp [Chart.add,Chart.next,add_assoc]
  · intro a
    simp [Chart.mul,h,A.zero]
  · intro a b
    simp [Chart.add,Chart.mul,Chart.next,mul_add]

theorem uniqueLaws {plus times : S → S → S} (h : Laws A.next o plus times) :
    plus = A.add ∧ times = A.mul := by
  have step (i : ℤ) : A.next (A.point i) = A.point (i+1) := by simp [Chart.next]
  have add (a : S) (i : ℤ) :
      A.point.symm (plus a (A.point i)) = A.point.symm a + i := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => simp [A.zero,h.addZero]
    | succ k _ ih =>
      rw [← step, h.addNext, Chart.next, Equiv.symm_apply_apply, ih, add_assoc]
    | pred k _ ih =>
      have v := h.addNext a (A.point (k-1))
      rw [step,sub_add_cancel] at v
      rw [v,Chart.next,Equiv.symm_apply_apply] at ih
      omega
  have ap : plus = A.add := by
    funext a b
    apply A.point.symm.injective
    simpa [Chart.add] using add a (A.point.symm b)
  have mul (a : S) (i : ℤ) :
      A.point.symm (times a (A.point i)) = A.point.symm a * i := by
    induction i using Int.inductionOn' (b := 0) with
    | zero =>
      rw [A.zero,h.mulZero,mul_zero]
      exact A.point.symm_apply_eq.mpr A.zero.symm
    | succ k _ ih =>
      rw [← step,h.mulNext,ap,Chart.add,Equiv.symm_apply_apply,ih,mul_add,mul_one]
    | pred k _ ih =>
      have v := h.mulNext a (A.point (k-1))
      rw [step,sub_add_cancel] at v
      rw [v,ap,Chart.add,Equiv.symm_apply_apply] at ih
      rw [mul_sub, mul_one]
      omega
  refine ⟨ap,?_⟩
  funext a b
  apply A.point.symm.injective
  simpa [Chart.mul] using mul a (A.point.symm b)

end IntegerLine
#print axioms IntegerLine.laws
#print axioms IntegerLine.uniqueLaws
end
end

-- Decoding
section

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
end
end

-- Cycle
section

/-! A transitive permutation, acting on a finite or infinite quotient.
No compatibility of the names of different quotient classes is assumed. -/
noncomputable section
namespace Incidence

private theorem equalSize {A B : Type*} {f : ℤ → A} {g : ℤ → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ker : ∀ a b, f a = f b ↔ g a = g b) : Nat.card A = Nat.card B := by
  choose u hu using hf
  let e : A → B := fun x => g (u x)
  have inj : Function.Injective e := by
    intro x y h
    have d := (ker (u x) (u y)).mpr h
    simpa only [hu] using d
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨a,rfl⟩ := hg y
    exact ⟨f a,(ker _ _).mp (hu _)⟩
  exact Nat.card_congr (Equiv.ofBijective e ⟨inj,onto⟩)

/-- A surjective two-sided sequence in which equality survives both shifts
is exactly periodic modulo the number of different values. For an infinite
range Nat.card is zero, so the conclusion says that there are no repetitions. -/
theorem cycle {B : Type*} (c : ℤ → B) (onto : Function.Surjective c)
    (step : ∀ i j : ℤ, c (i+1) = c (j+1) ↔ c i = c j) (a b : ℤ) :
    c a = c b ↔ (a : ZMod (Nat.card B)) = (b : ZMod (Nat.card B)) := by
  have shift (i j t : ℤ) : c (i+t) = c (j+t) ↔ c i = c j := by
    induction t using Int.inductionOn' (b := 0) with
    | zero => simp
    | succ t _ ih =>
      rw [← add_assoc, ← add_assoc, step]
      exact ih
    | pred t _ ih =>
      rw [← step (i+(t-1)) (j+(t-1)), add_assoc, add_assoc, sub_add_cancel]
      exact ih
  let H : AddSubgroup ℤ := {
    carrier := {d | ∀ i, c (i+d) = c i}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy i
      rw [← add_assoc]
      exact (hy _).trans (hx i)
    neg_mem' := by
      intro x hx i
      have e := hx (i + -x)
      rw [neg_add_cancel_right] at e
      exact e.symm
  }
  obtain ⟨d,hd⟩ := Int.subgroup_cyclic H
  rw [← AddSubgroup.zmultiples_eq_closure] at hd
  have same (i j : ℤ) : c i = c j ↔ (i : ZMod d.natAbs) = (j : ZMod d.natAbs) := by
    have mem : c i = c j ↔ j-i ∈ H := by
      constructor
      · intro eq t
        have z := (shift i j (t-i)).mpr eq
        rw [show i+(t-i) = t by omega, show j+(t-i) = t+(j-i) by omega] at z
        exact z.symm
      · intro h
        have z := h i
        rw [show i+(j-i) = j by omega] at z
        exact z.symm
    rw [mem, hd, Int.mem_zmultiples_iff,ZMod.intCast_eq_intCast_iff_dvd_sub,
      Int.natCast_natAbs, abs_dvd]
  have card : Nat.card B = d.natAbs := by
    rw [equalSize onto (ZMod.intCast_surjective (n:=d.natAbs)) same, Nat.card_zmod]
  rw [card]
  exact same a b

variable {S : Type*}

def transitiveStep (T : Equiv.Perm S) : Prop :=
  ∀ x y : S, ∃ n : ℤ, (T^n) x = y

theorem orbitBijective [Infinite S] (T : Equiv.Perm S) (tr : transitiveStep T) (x : S) :
    Function.Bijective (fun n : ℤ => (T^n) x) := by
  let c : ℤ → S := fun n => (T^n) x
  have f (a : ℤ) : c (a+1) = T (c a) := by
    simp [c, add_comm a (1 : ℤ), zpow_add]
  refine ⟨?_,tr x⟩
  intro a b eq
  have e := (cycle c (tr x) (fun i j => by rw [f,f,T.injective.eq_iff]) a b).mp eq
  rw [Nat.card_eq_zero_of_infinite, ZMod.intCast_eq_intCast_iff_dvd_sub,
    Nat.cast_zero] at e
  obtain ⟨t,ht⟩ := e
  rw [zero_mul] at ht
  omega

end Incidence
#print axioms Incidence.cycle
#print axioms Incidence.orbitBijective
end
end

-- Alignment
section

/-! The synchronization condition is intrinsic to the unlabelled comparisons. -/
noncomputable section
open IntegerLine
namespace Incidence
variable {S I : Type*}

/-- The local assumption permits a completely different partition for each channel. -/
def localClasses (E : I → S → S → Prop) (p : I → Nat.Primes) : Prop :=
  ∀ i, ∃ c : S → ZMod (p i).val, Function.Surjective c ∧
    ∀ a b, E i a b ↔ c a ≠ c b

def commonStep (E : I → S → S → Prop) (T : Equiv.Perm S) : Prop :=
  transitiveStep T ∧ ∀ i a b, E i (T a) (T b) ↔ E i a b

variable {E : I → S → S → Prop} {p : I → Nat.Primes} {T : Equiv.Perm S}

def orbitChart [Infinite S] (T : Equiv.Perm S) (h : transitiveStep T) (x : S) : ℤ ≃ S :=
  Equiv.ofBijective _ (orbitBijective T h x)

theorem nextOrbit [Infinite S] (h : transitiveStep T) (x : S) (n : ℤ) :
    orbitChart T h x (n+1) = T (orbitChart T h x n) := by
  change (T^(n+1)) x = T ((T^n) x)
  rw [add_comm n, zpow_add, zpow_one]
  rfl

theorem align [Infinite S] (loc : localClasses E p) (h : commonStep E T) (x : S) :
    represents E (orbitChart T h.1 x) p := by
  intro i a b
  let e := orbitChart T h.1 x
  obtain ⟨c,onto,hc⟩ := loc i
  have f (j k : ℤ) :
      (c ∘ e) (j+1) = (c ∘ e) (k+1) ↔ (c ∘ e) j = (c ∘ e) k := by
    have d := h.2 i (e j) (e k)
    rw [hc, hc] at d
    simp only [Function.comp_apply, e, nextOrbit]
    exact not_iff_not.mp d
  have v := cycle (c ∘ e) (onto.comp e.surjective) f a b
  rw [Nat.card_zmod] at v
  rw [hc]
  exact not_congr v

def successor (e : ℤ ≃ S) : Equiv.Perm S := (e.symm.trans (Equiv.addRight (1 : ℤ))).trans e

theorem shift (e : ℤ ≃ S) (n : ℤ) : successor e (e n) = e (n+1) := by
  simp [successor]

theorem stepOfChart {e : ℤ ≃ S} (h : represents E e p) : commonStep E (successor e) := by
  have orbit (a n : ℤ) : ((successor e)^n) (e a) = e (a+n) := by
    induction n using Int.inductionOn' (b := 0) with
    | zero => simp
    | succ k _ ih =>
      rw [add_comm k (1:ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, shift]
      congr 1
      omega
    | pred k _ ih =>
      apply (successor e).injective
      have H : successor e * (successor e)^(k-1) = (successor e)^k := by
        calc
          _ = (successor e)^((1:ℤ)+(k-1)) := by rw [zpow_add, zpow_one]
          _ = _ := by rw [show 1+(k-1) = k by omega]
      rw [← Equiv.Perm.mul_apply, H, ih, shift]
      congr 1
      omega
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact ⟨b-a, by rw [orbit,show a+(b-a) = b by omega]⟩
  · intro i x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [shift,shift,h,h]
    simp

theorem alignment_iff [Infinite S] (loc : localClasses E p) :
    (∃ T, commonStep E T) ↔ ∃ e : ℤ ≃ S, represents E e p := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    exact ⟨_,align loc h x⟩
  · rintro ⟨e,g⟩
    exact ⟨_,stepOfChart g⟩

theorem backwards (h : commonStep E T) : commonStep E T⁻¹ := by
  constructor
  · intro x y
    obtain ⟨n,hn⟩ := h.1 x y
    refine ⟨-n,?_⟩
    rw [zpow_neg, inv_zpow, inv_inv]
    exact hn
  · intro i a b
    simpa using (h.2 i (T⁻¹ a) (T⁻¹ b)).symm

theorem orbitZero [Infinite S] (h : transitiveStep T) (x : S) : orbitChart T h x 0 = x := by
  change (T^(0:ℤ)) x = x
  simp
theorem orbitOne [Infinite S] (h : transitiveStep T) (x : S) : orbitChart T h x 1 = T x := by
  change (T^(1:ℤ)) x = T x
  simp

theorem stepUnique [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    {U : Equiv.Perm S} (h : commonStep E T) (k : commonStep E U) {x : S} (eq : T x = U x) :
    T = U := by
  have e := numberingUnique (align loc h x) all (align loc k x)
    (by rw [orbitZero,orbitZero]) (by rw [orbitOne,orbitOne,eq])
  ext y
  obtain ⟨n,rfl⟩ := (orbitChart T h.1 x).surjective y
  rw [← nextOrbit, e, nextOrbit]

theorem neighborsOf [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) (x y : S) :
    adjacent E x y ↔ y = T⁻¹ x ∨ y = T x := by
  obtain ⟨n,rfl⟩ := (orbitChart T h.1 x).surjective y
  have e := edges (align loc h x) all 0 n
  rw [orbitZero] at e
  have neg : orbitChart T h.1 x (0-1) = T⁻¹ x := by
    change (T^((0:ℤ)-1)) x = T⁻¹ x
    simp
  rw [e,← neg,← orbitOne h.1 x]
  simp only [Equiv.apply_eq_iff_eq, Adj, zero_add]

/-- An intrinsic recognition test for a single directed step. -/
theorem fromEdge [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) (x y : S) :
    adjacent E x y ↔ ∃! U, commonStep E U ∧ U x = y := by
  constructor
  · intro a
    have ex : ∃ U, commonStep E U ∧ U x = y := by
      rcases (neighborsOf loc all h x y).mp a with e|e
      · exact ⟨_,backwards h,e.symm⟩
      · exact ⟨_,h,e.symm⟩
    obtain ⟨U,k,e⟩ := ex
    exact ⟨U, ⟨k,e⟩, fun V v => stepUnique loc all v.1 k (v.2.trans e.symm)⟩
  · rintro ⟨U,⟨k,rfl⟩,_⟩
    exact (neighborsOf loc all k x _).mpr (.inr rfl)

theorem exactlyTwo [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) {U : Equiv.Perm S} (k : commonStep E U) :
    U = T ∨ U = T⁻¹ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  have a := (neighborsOf loc all k x _).mpr (.inr rfl)
  rcases (neighborsOf loc all h x _).mp a with e|e
  · exact Or.inr (stepUnique loc all k (backwards h) e)
  · exact Or.inl (stepUnique loc all k h e)

end Incidence
#print axioms Incidence.alignment_iff
#print axioms Incidence.stepUnique
#print axioms Incidence.fromEdge
#print axioms Incidence.exactlyTwo
end
end

-- Translations
section

/-! From the bare family of binary relations to a canonical ring.
The subgroup is defined without a base point, a chosen step, a coordinate
map, a numbering of the channels or recursive arithmetic laws. -/
noncomputable section
namespace Incidence
variable {S I : Type*}

/-- No nonempty proper union of orbits. The predicate uses sets,
a permutation and the family of relations, with no integer parameter. -/
def motion (E : I → S → S → Prop) (T : Equiv.Perm S) : Prop :=
  (∀ A : Set S, A.Nonempty → (∀ x, T x ∈ A ↔ x ∈ A) → A = Set.univ) ∧
  ∀ i a b, E i (T a) (T b) ↔ E i a b

theorem motion_iff {E : I → S → S → Prop} {T : Equiv.Perm S} :
    motion E T ↔ commonStep E T := by
  unfold motion commonStep
  apply and_congr_left'
  constructor
  · intro f x y
    let A : Set S := Set.range (fun n : ℤ => (T^n) x)
    have step (k : ℤ) : (T^(k+1)) x = T ((T^k) x) := by
      rw [add_comm k, zpow_add, zpow_one]
      rfl
    have all : A = Set.univ := by
      apply f A ⟨_,0,rfl⟩
      intro z
      constructor
      · rintro ⟨m,h⟩
        refine ⟨m-1,T.injective ?_⟩
        change T ((T^(m-1)) x) = T z
        rw [← step, sub_add_cancel]
        exact h
      · rintro ⟨m,rfl⟩
        exact ⟨m+1,step m⟩
    have hy : y ∈ A := all.symm ▸ Set.mem_univ y
    exact hy
  · intro f A ha stable
    obtain ⟨x,hx⟩ := ha
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨n,rfl⟩ := f x y
    have step (k : ℤ) : (T^(k+1)) x = T ((T^k) x) := by
      rw [add_comm k, zpow_add, zpow_one]
      rfl
    induction n using Int.inductionOn' (b := 0) with
    | zero => simpa using hx
    | succ k _ ih => rw [step, stable]; exact ih
    | pred k _ ih => rw [← stable, ← step, sub_add_cancel]; exact ih

def translations (E : I → S → S → Prop) : Subgroup (Equiv.Perm S) :=
  Subgroup.centralizer {T | motion E T}

variable {E : I → S → S → Prop} {p : I → Nat.Primes} {T : Equiv.Perm S}

theorem translationPower [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) (g : Equiv.Perm S) :
    g ∈ translations E ↔ ∃ n : ℤ, g = T^n := by
  rw [translations, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨n,hn⟩ := h.1 x (g x)
    refine ⟨n,?_⟩
    have comm : Commute T g := hg T (motion_iff.mpr h)
    ext y
    obtain ⟨k,rfl⟩ := h.1 x y
    rw [← Equiv.Perm.mul_apply, ← (comm.zpow_left k).eq, Equiv.Perm.mul_apply,
      ← hn, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← zpow_add, add_comm k n]
  · rintro ⟨n,rfl⟩ U hu
    rcases exactlyTwo loc all h (motion_iff.mp hu) with hU|hU <;> subst U
    · exact ((Commute.refl T).zpow_right n).eq
    · exact (((Commute.refl T).inv_left).zpow_right n).eq

abbrev ShiftGroup (E : I → S → S → Prop) := Additive (translations E)

def coord [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) : ℤ ≃+ ShiftGroup E := by
  let f : ℤ → ShiftGroup E := fun n =>
    Additive.ofMul ⟨T^n, (translationPower loc all h _).mpr ⟨n,rfl⟩⟩
  have inj : Function.Injective f := by
    intro a b he
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    have eq : T^a = T^b := congrArg (fun u : ShiftGroup E => u.toMul.val) he
    exact (orbitBijective T h.1 x).1 (congrArg (fun g : Equiv.Perm S => g x) eq)
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨n,hn⟩ := (translationPower loc all h _).mp u.toMul.property
    exact ⟨n,congrArg Additive.ofMul (show (f n).toMul = u.toMul by
      apply Subtype.ext
      exact hn.symm)⟩
  refine { Equiv.ofBijective f ⟨inj,onto⟩ with map_add' := ?_ }
  intro a b
  change f (a+b) = f a + f b
  apply Additive.toMul.injective
  apply Subtype.ext
  exact zpow_add T a b

theorem abelian [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) : ∀ x y : ShiftGroup E, x + y = y + x := by
  let e := coord loc all h
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  rw [← map_add,← map_add,add_comm a b]

abbrev abelianGroup (comm : ∀ x y : ShiftGroup E, x+y = y+x) : AddCommGroup (ShiftGroup E) :=
  { (inferInstance : AddGroup (ShiftGroup E)) with add_comm := comm }

/-- On an infinite cyclic group the *canonical* unital ring map is a bijection.
The chosen group coordinate occurs only in the proof of bijectivity. -/
theorem endomorphisms {G : Type*} [AddCommGroup G] (e : ℤ ≃+ G) :
    Function.Bijective (Int.castRingHom (AddMonoid.End G)) := by
  have mul (i j : ℤ) : i • j = i*j := by simp
  have pow (a b : ℤ) : (Int.castRingHom (AddMonoid.End G) a) (e b) = e (a*b) := by
    change (a : AddMonoid.End G) (e b) = _
    rw [AddMonoid.End.intCast_apply, ← map_zsmul, mul]
  constructor
  · intro a b h
    have v := congrArg (fun f : AddMonoid.End G => f (e 1)) h
    change (Int.castRingHom (AddMonoid.End G) a) (e 1) =
      (Int.castRingHom (AddMonoid.End G) b) (e 1) at v
    rw [pow,pow,mul_one,mul_one] at v
    exact e.injective v
  · intro f
    obtain ⟨a,ha⟩ := e.surjective (f (e 1))
    refine ⟨a,?_⟩
    ext x
    obtain ⟨b,rfl⟩ := e.surjective x
    rw [pow, mul_comm a b, ← mul b a, map_zsmul, ha, ← map_zsmul, ← map_zsmul,
      mul,mul_one]

def CanonicalRing (G : Type*) [AddCommGroup G] : Prop :=
  Function.Bijective (Int.castRingHom (AddMonoid.End G))

theorem ringFromRelations [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (existsStep : ∃ T, motion E T) :
    ∃ comm : ∀ x y : ShiftGroup E, x+y = y+x,
      @CanonicalRing (ShiftGroup E) (abelianGroup comm) := by
  obtain ⟨T,hm⟩ := existsStep
  have h := motion_iff.mp hm
  refine ⟨abelian loc all h, ?_⟩
  exact @endomorphisms (ShiftGroup E) (abelianGroup (abelian loc all h)) (coord loc all h)

/-- Every unital isomorphism from the integers agrees with this one. -/
theorem uniqueRing {G : Type*} [AddCommGroup G] (h : CanonicalRing G) :
    ∃! f : ℤ ≃+* AddMonoid.End G, ∀ k : ℤ, ∀ x : G, f k x = k • x := by
  let e := RingEquiv.ofBijective (Int.castRingHom (AddMonoid.End G)) h
  refine ⟨e, fun k x => ?_, fun g _ => ?_⟩
  · exact AddMonoid.End.intCast_apply k x
  · apply RingEquiv.ext
    intro i
    simpa only [Int.cast_id] using (map_intCast g i).trans (map_intCast e i).symm

end Incidence
#print axioms Incidence.uniqueRing
#print axioms Incidence.motion_iff
#print axioms Incidence.translationPower
#print axioms Incidence.coord
#print axioms Incidence.endomorphisms
#print axioms Incidence.ringFromRelations
end
end

-- Misalignment
section

/-! Each channel can separately be exactly right while the family fails.
Swap just two points in the binary channel. -/
noncomputable section
namespace Incidence
namespace Misalignment

def swapAt (p : Nat.Primes) : Equiv.Perm ℤ :=
  if p.val = 2 then Equiv.swap 0 1 else Equiv.refl _

def crossed (p : Nat.Primes) (x y : ℤ) :=
  (swapAt p x : ZMod p.val) ≠ (swapAt p y : ZMod p.val)

theorem locallyCorrect : localClasses crossed id := by
  intro p
  exact ⟨fun x => (swapAt p x : ZMod p.val),
    (ZMod.intCast_surjective (n := p.val)).comp (swapAt p).surjective, fun _ _ => Iff.rfl⟩

theorem allPowers (k : ℕ) : adjacent crossed 0 ((2:ℤ)^(k+1)) := by
  intro p
  unfold crossed swapAt
  split
  · rename_i hp
    have ne : (2:ℤ)^(k+1) ≠ 0 := by positivity
    have ng : (2:ℤ)^(k+1) ≠ 1 := (one_lt_pow₀ (by norm_num : (1:ℤ) < 2)
      (Nat.succ_ne_zero k)).ne'
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ne ng]
    rw [ne_eq, ZMod.intCast_eq_intCast_iff_dvd_sub, hp, pow_succ]
    norm_num
  · rename_i hp
    rw [Equiv.refl_apply,Equiv.refl_apply,ne_eq,ZMod.intCast_eq_intCast_iff_dvd_sub,
      sub_zero, Int.natCast_dvd,Int.natAbs_pow]
    intro h
    have d : p.val ∣ 2 := p.2.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime Nat.prime_two).mp d with bad|bad
    · exact p.2.ne_one bad
    · exact hp bad

theorem noStep : ¬ ∃ T, commonStep crossed T := by
  rintro ⟨T,h⟩
  have a := (neighborsOf locallyCorrect Function.surjective_id h 0 _).mp (allPowers 0)
  have b := (neighborsOf locallyCorrect Function.surjective_id h 0 _).mp (allPowers 1)
  have c := (neighborsOf locallyCorrect Function.surjective_id h 0 _).mp (allPowers 2)
  norm_num at a b c
  omega

theorem noChart : ¬ ∃ e : ℤ ≃ ℤ, represents crossed e id :=
  mt (alignment_iff locallyCorrect).mpr noStep

end Misalignment
end Incidence
#print axioms Incidence.Misalignment.locallyCorrect
#print axioms Incidence.Misalignment.allPowers
#print axioms Incidence.Misalignment.noStep
#print axioms Incidence.Misalignment.noChart
end
end

-- Shadows
section

/-! Forget all the channels and retain only the neighbor graph. Its invariant
partitions form the divisibility order, with the prime tests as its atoms.
A relation records when two points are in *different* classes. -/
noncomputable section
open IntegerLine
namespace Incidence
variable {S I : Type*} {G R : S → S → Prop} {e : ℤ ≃ S}

def invariantTest (G R : S → S → Prop) : Prop :=
  Equivalence (fun x y => ¬ R x y) ∧
  ∀ t : Equiv.Perm S, (∀ x y, G (t x) (t y) ↔ G x y) →
    ∀ x y, R (t x) (t y) ↔ R x y

def atom (G R : S → S → Prop) : Prop :=
  invariantTest G R ∧ (∃ x y, R x y) ∧
    ∀ P : S → S → Prop, invariantTest G P → (∃ x y, P x y) → P ≤ R → P = R

def residue (e : ℤ ≃ S) (n : ℕ) (x y : S) : Prop :=
  (e.symm x : ZMod n) ≠ (e.symm y : ZMod n)

theorem residue_iff (e : ℤ ≃ S) (n : ℕ) (a b : ℤ) :
    residue e n (e a) (e b) ↔ ¬ n ∣ (b-a).natAbs := by
  simp only [residue, Equiv.symm_apply_apply, ne_eq,
    ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_dvd]

theorem residue_le (e : ℤ ≃ S) (n m : ℕ) :
    residue e n ≤ residue e m ↔ n ∣ m := by
  constructor
  · intro h
    by_contra bad
    have no : ¬ n ∣ ((m:ℤ)-0).natAbs := by simpa using bad
    have f := (residue_iff e m 0 m).mp (h _ _ ((residue_iff e n 0 m).mpr no))
    exact f (by simp)
  · intro d x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [residue_iff, residue_iff]
    exact fun h hm => h (dvd_trans d hm)

theorem residue_inj (e : ℤ ≃ S) : Function.Injective (residue e) := by
  intro n m eq
  exact Nat.dvd_antisymm ((residue_le e n m).mp eq.le) ((residue_le e m n).mp eq.ge)

theorem active (e : ℤ ≃ S) (n : ℕ) :
    (∃ x y, residue e n x y) ↔ n ≠ 1 := by
  constructor
  · rintro ⟨x,y,h⟩ rfl
    exact h (Subsingleton.elim _ _)
  · intro h
    exact ⟨e 0,e 1,(residue_iff e n 0 1).mpr (by simpa using h)⟩

private theorem diffInvariant (f : ℤ → ℤ) (hin : Function.Injective f)
    (step : ∀ j, Adj (f j) (f (j+1))) (a b : ℤ) :
    (f b - f a).natAbs = (b-a).natAbs := by
  have dir := step 0
  rw [zero_add] at dir
  rcases dir with d|d
  · let g := fun j => f 0 - f j
    have gi : Function.Injective g := by
      intro x y he
      apply hin
      dsimp [g] at he
      omega
    have gs : ∀ j, Adj (g j) (g (j+1)) := by
      intro j
      have u := step j
      unfold Adj at u ⊢
      dsimp [g]
      omega
    have k := rigid gi gs (by simp [g]) (by dsimp [g]; omega)
    have t := k a
    have u := k b
    dsimp [g] at t u
    omega
  · let g := fun j => f j - f 0
    have gi : Function.Injective g := by
      intro x y he
      apply hin
      dsimp [g] at he
      omega
    have gs : ∀ j, Adj (g j) (g (j+1)) := by
      intro j
      have u := step j
      unfold Adj at u ⊢
      dsimp [g]
      omega
    have k := rigid gi gs (by simp [g]) (by dsimp [g]; omega)
    have t := k a
    have u := k b
    dsimp [g] at t u
    omega

theorem invariant_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) :
    invariantTest G R ↔ ∃ n, R = residue e n := by
  constructor
  · rintro ⟨eqv,h⟩
    let s : Setoid S := ⟨_,eqv⟩
    let c : ℤ → Quotient s := fun a => Quotient.mk s (e a)
    have same (a b : ℤ) : c a = c b ↔ ¬ R (e a) (e b) := Quotient.eq
    have onto : Function.Surjective c := by
      intro y
      obtain ⟨x,rfl⟩ := Quotient.exists_rep y
      obtain ⟨a,rfl⟩ := e.surjective x
      exact ⟨a,rfl⟩
    have auto : ∀ x y, G (successor e x) (successor e y) ↔ G x y := by
      intro x y
      obtain ⟨a,rfl⟩ := e.surjective x
      obtain ⟨b,rfl⟩ := e.surjective y
      rw [shift,shift,line,line]
      unfold Adj
      omega
    have sh (a b : ℤ) : c (a+1) = c (b+1) ↔ c a = c b := by
      rw [same,same,← shift,← shift,h _ auto]
    refine ⟨Nat.card (Quotient s),?_⟩
    funext x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    apply propext
    rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,ne_eq,← cycle c onto sh,same,not_not]
  · rintro ⟨n,rfl⟩
    constructor
    · simp only [residue, ne_eq, not_not]
      exact ⟨fun _ => rfl,fun h => h.symm,fun a b => a.trans b⟩
    intro t ht x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    let f := (e.trans t).trans e.symm
    have eq (j : ℤ) : e (f j) = t (e j) := by simp [f]
    have step (j : ℤ) : Adj (f j) (f (j+1)) := by
      rw [← line,eq,eq,ht,line]
      exact .inr rfl
    rw [← eq, ← eq, residue_iff,residue_iff,diffInvariant _ f.injective step]

theorem atom_iff (line : ∀ a b, G (e a) (e b) ↔ Adj a b) :
    atom G R ↔ ∃ p : Nat.Primes, R = residue e p.val := by
  constructor
  · rintro ⟨h,ne,hmin⟩
    obtain ⟨n,rfl⟩ := (invariant_iff line).mp h
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ((active e n).mp ne)
    exact ⟨⟨p,hp⟩,(hmin (residue e p) ((invariant_iff line).mpr ⟨_,rfl⟩)
      ((active e p).mpr hp.ne_one) ((residue_le e p n).mpr d)).symm⟩
  · rintro ⟨p,rfl⟩
    refine ⟨(invariant_iff line).mpr ⟨_,rfl⟩,(active e _).mpr p.2.ne_one,?_⟩
    intro P hp ne le
    obtain ⟨n,rfl⟩ := (invariant_iff line).mp hp
    have d := (residue_le e n p.val).mp le
    have eq := ((Nat.dvd_prime p.2).mp d).resolve_left ((active e n).mp ne)
    rw [eq]

/-- Erase all channel identities. The set of distinct comparisons can be recovered
exactly from a single graph, without naming any prime in the reconstruction. -/
theorem roundTrip {E : I → S → S → Prop} {p : I → Nat.Primes}
    (g : represents E e p) (all : Function.Surjective p) (R : S → S → Prop) :
    atom (adjacent E) R ↔ ∃ i, R = E i := by
  have name (i : I) : E i = residue e (p i).val := by
    funext x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact propext (by rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,g])
  rw [atom_iff (edges g all)]
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨i,rfl⟩ := all q
    exact ⟨i,(name i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨p i,name i⟩

end Incidence
#print axioms Incidence.residue_le
#print axioms Incidence.residue_inj
#print axioms Incidence.invariant_iff
#print axioms Incidence.atom_iff
#print axioms Incidence.roundTrip
end
end

-- Erasure
section

/-! The neighbor graph determines the missing comparisons and an independent
readout of all integer distances by the sizes of invariant quotients. -/
noncomputable section
open IntegerLine
namespace Incidence
variable {S : Type*} {G : S → S → Prop} {e : ℤ ≃ S}

def allAtoms (G : S → S → Prop) : {R // atom G R} → S → S → Prop := fun i => i.val

/-- A bare chain gives all prime channels and each occurs exactly once. -/
theorem recoverAtoms (line : ∀ a b, G (e a) (e b) ↔ Adj a b) :
    ∃ q : {R // atom G R} ≃ Nat.Primes, represents (allAtoms G) e q ∧ adjacent (allAtoms G) = G := by
  have pick : ∀ i : {R // atom G R}, ∃ p : Nat.Primes, i.val = residue e p.val :=
    fun i => (atom_iff line).mp i.2
  choose p hp using pick
  have inj : Function.Injective p := by
    intro i j h
    apply Subtype.ext
    rw [hp,h,hp]
  have onto : Function.Surjective p := by
    intro r
    let j : {R // atom G R} := ⟨residue e r.val,(atom_iff line).mpr ⟨r,rfl⟩⟩
    exact ⟨j,Subtype.ext (residue_inj e (hp j).symm)⟩
  have g : represents (allAtoms G) e p := by
    intro i a b
    rw [allAtoms, hp, residue, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨Equiv.ofBijective p ⟨inj,onto⟩,g,?_⟩
  funext x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  exact propext ((edges g onto a b).trans (line a b).symm)

theorem fromChain [Infinite S] (h : Chain G) :
    ∃ (e : ℤ ≃ S) (q : {R // atom G R} ≃ Nat.Primes),
      represents (allAtoms G) e q ∧ adjacent (allAtoms G) = G := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨y,_,_,hey⟩ := h.two x
  obtain ⟨A⟩ := IntegerLine.coordinate h ((hey y).mpr (.inl rfl))
  exact ⟨A.point,recoverAtoms A.edge⟩

/-- The finest invariant partition identifying x and y. The use of an existential
means that this test distinguishes u and v if any eligible partition can. -/
def finest (G : S → S → Prop) (x y u v : S) : Prop :=
  ∃ P, invariantTest G P ∧ ¬ P x y ∧ P u v

theorem finest_eq (line : ∀ a b, G (e a) (e b) ↔ Adj a b) (a b : ℤ) :
    finest G (e a) (e b) = residue e (b-a).natAbs := by
  funext u v
  apply propext
  constructor
  · rintro ⟨P,h,n,hP⟩
    obtain ⟨m,rfl⟩ := (invariant_iff line).mp h
    rw [residue_iff,not_not] at n
    exact ((residue_le e _ _).mpr n) u v hP
  · intro h
    exact ⟨_,(invariant_iff line).mpr ⟨_,rfl⟩,
      fun v => ((residue_iff e _ a b).mp v) (dvd_refl _),h⟩

theorem size_of_residue (e : ℤ ≃ S) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    capacity (residue e n) k ↔ k = n := by
  have : NeZero n := ⟨hn⟩
  have test (l : ℕ) : fits (residue e n) l ↔ l ≤ n := by
    constructor
    · rintro ⟨f,h⟩
      let a : Fin l → ZMod n := fun j => e.symm (f j)
      have inj : Function.Injective a := by
        intro i j eq
        exact of_not_not (fun ne => h i j ne eq)
      have card := Fintype.card_le_of_injective a inj
      simpa only [Fintype.card_fin,ZMod.card] using card
    · intro bound
      refine ⟨fun j => e j.val,?_⟩
      intro i j ne
      rw [residue,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Int.cast_natCast,Int.cast_natCast]
      intro eq
      have w := congrArg (fun x : ZMod n => x.val) eq
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt bound),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt bound)] at w
      exact ne (Fin.ext w)
  rw [capacity, test, test]
  omega

theorem distance (line : ∀ a b, G (e a) (e b) ↔ Adj a b) {a b : ℤ} (hne : a ≠ b) (k : ℕ) :
    capacity (finest G (e a) (e b)) k ↔ k = (b-a).natAbs := by
  rw [finest_eq line, size_of_residue _ (by omega : (b-a).natAbs ≠ 0)]

end Incidence
#print axioms Incidence.recoverAtoms
#print axioms Incidence.fromChain
#print axioms Incidence.finest_eq
#print axioms Incidence.size_of_residue
#print axioms Incidence.distance
end
end

-- Levels
section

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
end
end

-- Conclusion
section
noncomputable section
open IntegerLine
namespace Incidence
variable {S I : Type*} {E : I → S → S → Prop} {p : I → Nat.Primes}

/-- A property of the anonymous family of binary graphs. It names no coordinates. -/
def recoversRing (E : I → S → S → Prop) : Prop :=
  ∃ comm : ∀ x y : ShiftGroup E, x+y = y+x,
    @CanonicalRing (ShiftGroup E) (abelianGroup comm)

theorem classesOfIndependent (e : I → (ℤ ≃ S))
    (g : ∀ i (a b : ℤ), E i (e i a) (e i b) ↔
      (a : ZMod (p i).val) ≠ (b : ZMod (p i).val)) : localClasses E p := by
  intro i
  refine ⟨fun u => ((e i).symm u : ℤ), (ZMod.intCast_surjective (n:=(p i).val)).comp
    (e i).symm.surjective, ?_⟩
  intro a b
  simpa using g i ((e i).symm a) ((e i).symm b)

theorem recover [Infinite S] {e : ℤ ≃ S} (g : represents E e p) (all : Function.Surjective p) :
    (∀ i k, capacity (E i) k ↔ k = (p i).val) ∧
    (∀ a b, adjacent E (e a) (e b) ↔ Adj a b) ∧
    (∃ T, motion E T) ∧ recoversRing E := by
  have loc := classesOfIndependent (E:=E) (p:=p) (fun _ => e) g
  have ex : ∃ T, motion E T := ⟨_, motion_iff.mpr (stepOfChart g)⟩
  exact ⟨primeRecovered g, edges g all, ex, ringFromRelations loc all ex⟩

/-- Recover the ring and all prime comparison channels from an infinite
connected two-regular simple graph alone. No prime family is assumed. -/
theorem intrinsic [Infinite S] {G : S → S → Prop} (h : Chain G) :
    adjacent (allAtoms G) = G ∧ recoversRing (allAtoms G) ∧
      ∀ x y, x ≠ y → ∃! k, capacity (finest G x y) k := by
  obtain ⟨e,q,g,back⟩ := fromChain h
  refine ⟨back,(recover g q.surjective).2.2.2,?_⟩
  have line := edges g q.surjective
  rw [back] at line
  intro x y ne
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  have char := distance line (show a ≠ b from fun t => ne (congrArg e t))
  exact ⟨_,(char _).mpr rfl,fun k hk => (char k).mp hk⟩

theorem chainOfChart {G : S → S → Prop} {e : ℤ ≃ S}
    (line : ∀ a b, G (e a) (e b) ↔ Adj a b) : Chain G := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [line,line]
    unfold Adj
    omega
  · intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [line]
    unfold Adj
    omega
  · intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    refine ⟨e (a-1),e (a+1),e.injective.ne (by omega),?_⟩
    intro y
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [line,e.injective.eq_iff,e.injective.eq_iff]
    rfl
  · rintro A ⟨x,hx⟩ closed
    obtain ⟨a,rfl⟩ := e.surjective x
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨b,rfl⟩ := e.surjective y
    induction b using Int.inductionOn' (b := a) with
    | zero => exact hx
    | succ j _ ih => exact closed _ ih _ ((line _ _).mpr (.inr rfl))
    | pred j _ ih => exact closed _ ih _ ((line _ _).mpr (.inl rfl))

/-- A criterion for a family of anonymous comparisons, with no arithmetic
or choice of traversing permutation mentioned on the graph side. -/
theorem recognition [Infinite S] (E : I → S → S → Prop) :
    (Chain (adjacent E) ∧ ∀ R, atom (adjacent E) R ↔ ∃ i, R = E i) ↔
      ∃ (e : ℤ ≃ S) (q : I → Nat.Primes), Function.Surjective q ∧ represents E e q := by
  constructor
  · rintro ⟨ch,hs⟩
    obtain ⟨e,q,g,_⟩ := fromChain ch
    let j : I → {R // atom (adjacent E) R} := fun i => ⟨E i,(hs _).mpr ⟨i,rfl⟩⟩
    have onto : Function.Surjective j := by
      intro r
      obtain ⟨i,h⟩ := (hs r.val).mp r.2
      exact ⟨i,Subtype.ext h.symm⟩
    exact ⟨e,q ∘ j,q.surjective.comp onto,fun i => g (j i)⟩
  · rintro ⟨e,q,onto,g⟩
    exact ⟨chainOfChart (edges g onto),roundTrip g onto⟩

end Incidence
#print axioms Incidence.recover
#print axioms Incidence.intrinsic
#print axioms Incidence.chainOfChart
#print axioms Incidence.recognition
end
end

/-! The passage from the film's exact buttons to the unmarked graph. -/
noncomputable section
namespace ButtonLine
open CircleIntegerGeometry IntegerLine Incidence

abbrev Button := {f : S1 → S1 // Continuous f ∧ ∀ x, f (x+x) = f x + f x}

def winding (m : ℤ) : Button :=
  ⟨fun x => m • x, (endOfInt m).continuous, fun x => smul_add m x x⟩

theorem buttons : Function.Bijective winding := by
  constructor
  · intro m n eq
    have h := (Motion.double_exact (winding m).property.1).mp (winding m).property.2
    apply h.unique
    · exact fun _ => rfl
    · intro x
      rw [eq]
      rfl
  · intro f
    obtain ⟨n,h,_⟩ := (Motion.double_exact f.property.1).mp f.property.2
    exact ⟨n, Subtype.ext (funext fun x => (h x).symm)⟩

def chart : ℤ ≃ Button := Equiv.ofBijective winding buttons

def meetings (f g : Button) := {x : S1 // f.val x = g.val x}

/-- A meeting at a complete turn is the same point as the initial meeting. -/
theorem count_meetings {a b : ℤ} (ne : a ≠ b) :
    Nat.card (meetings (chart a) (chart b)) = (b-a).natAbs := by
  let K := (endOfInt (b-a)).hom.toAddMonoidHom.ker
  have h : ∀ x : S1, (chart a).val x = (chart b).val x ↔ x ∈ K := by
    intro x
    change a • x = b • x ↔ (b-a) • x = 0
    rw [sub_smul, sub_eq_zero, eq_comm]
  let e : meetings (chart a) (chart b) ≃ K :=
    { toFun := fun x => ⟨x.val,(h x.val).mp x.property⟩
      invFun := fun x => ⟨x.val,(h x.val).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact ((circleEnd_ker_card (b-a)).1 (sub_ne_zero.mpr ne.symm)).2

def neighbors (f g : Button) := f ≠ g ∧ Nat.card (meetings f g) = 1

theorem neighbors_iff (a b : ℤ) : neighbors (chart a) (chart b) ↔ Adj a b := by
  unfold neighbors Adj
  rw [Ne,chart.injective.eq_iff]
  by_cases h : a = b
  · constructor
    · rintro ⟨hh,_⟩
      exact (hh h).elim
    · rintro (eq|eq) <;> omega
  rw [count_meetings h]
  omega

/-- The graph of meetings alone recovers its arithmetic of translations. -/
theorem arithmetic_of_meetings :
    Chain neighbors ∧ adjacent (allAtoms neighbors) = neighbors ∧
    recoversRing (allAtoms neighbors) := by
  let _ : Infinite Button := Infinite.of_injective chart chart.injective
  have chain := chainOfChart (e := chart) (G := neighbors) neighbors_iff
  have r := intrinsic chain
  exact ⟨chain, r.1, r.2.1⟩
end ButtonLine
#print axioms ButtonLine.buttons
#print axioms ButtonLine.count_meetings
#print axioms ButtonLine.neighbors_iff
#print axioms ButtonLine.arithmetic_of_meetings
end

-- What labels contribute
section
noncomputable section
open IntegerLine
namespace BeadChain

variable {S : Type*} {G : S → S → Prop} {o u v : S}

/-- Every point chooses one neighbour. On each edge exactly one end points
to the other. Neither a numbering nor a distinguished edge is supplied. -/
def Direction (G : S → S → Prop) (f : S → S) : Prop :=
  ∀ x, G x (f x) ∧ ∀ y, G x y → (f y = x ↔ f x ≠ y)

/-- The successor rules of arithmetic with a specified zero and some
consistent direction. All the operations in this predicate act on points. -/
def Compatible (G : S → S → Prop) (o : S) (plus times : S → S → S) : Prop :=
  ∃ f, Direction G f ∧ Laws f o plus times

/-- Agreement at one point propagates to both neighbours, hence everywhere. -/
theorem directionRigid (h : Chain G) {f g : S → S}
    (hf : Direction G f) (hg : Direction G g) (atO : f o = g o) : f = g := by
  have all : {x | f x = g x} = Set.univ := by
    apply h.connected _ ⟨o, atO⟩
    intro x hx y xy
    change f x = g x at hx
    change f y = g y
    have test : f y = x ↔ g y = x := by rw [(hf x).2 y xy, (hg x).2 y xy, hx]
    by_cases fy : f y = x
    · exact fy.trans (test.mp fy).symm
    · have choices := h.covers (hf y).1 (h.symm xy) fy (g y)
      exact ((choices.mp (hg y).1).resolve_right (mt test.mpr fy)).symm
  funext x
  exact (show x ∈ {x | f x = g x} from all.symm ▸ Set.mem_univ x)

private theorem directionOf (A : Chart G o u) : Direction G A.next := by
  intro x
  obtain ⟨a,rfl⟩ := A.point.surjective x
  constructor
  · simp only [Chart.next, Equiv.symm_apply_apply, A.edge]
    exact .inr rfl
  · intro y xy
    obtain ⟨b,rfl⟩ := A.point.surjective y
    rw [A.edge] at xy
    simp only [Chart.next, Equiv.symm_apply_apply, A.point.injective.eq_iff, ne_eq]
    unfold Adj at xy
    omega

private theorem startsAt (A : Chart G o u) : A.next o = u := by
  have hz : A.point.symm o = 0 := A.point.symm_apply_eq.mpr A.zero.symm
  simp [Chart.next, hz, A.one]

/-- An ordered edge fixes both the direction and all point operations
satisfying the successor rules. -/
theorem operationsFromEdge (h : Chain G) (A : Chart G o u)
    {f : S → S} (hf : Direction G f) (first : f o = u)
    {plus times : S → S → S} (lawsF : Laws f o plus times) :
    plus = A.add ∧ times = A.mul := by
  rw [directionRigid h hf (directionOf A) (first.trans (startsAt A).symm)] at lawsF
  exact uniqueLaws A lawsF

/-- A symmetry preserves all links in both directions. -/
def Symmetry (G : S → S → Prop) (f : Equiv.Perm S) : Prop :=
  ∀ x y, G (f x) (f y) ↔ G x y

/-- When the two inputs coincide, the nonidentity condition is essential. -/
def Mirror (G : S → S → Prop) (x z : S) (f : Equiv.Perm S) : Prop :=
  Symmetry G f ∧ f x = z ∧ f z = x ∧ f ≠ 1

/-- The point obtained by exchanging the outer points and tracking the middle one. -/
def ReflectsTo (G : S → S → Prop) (x y z w : S) : Prop :=
  ∃ f, Mirror G x z f ∧ f y = w

theorem symmetryForms (A : Chart G o u) {f : Equiv.Perm S} (hf : Symmetry G f) :
    (∃ k : ℤ, ∀ i, f (A.point i) = A.point (i + k)) ∨
    (∃ k : ℤ, ∀ i, f (A.point i) = A.point (k - i)) := by
  let g := (A.point.trans f).trans A.point.symm
  have eq (i : ℤ) : A.point (g i) = f (A.point i) := by simp [g]
  have step (i : ℤ) : Adj (g i) (g (i+1)) := by
    rw [← A.edge, eq, eq, hf, A.edge]
    exact .inr rfl
  have dist := Incidence.diffInvariant g g.injective step
  have dir := step 0
  rw [zero_add] at dir
  rcases dir with neg | pos
  · right
    refine ⟨g 0, fun i => ?_⟩
    rw [← eq, A.point.injective.eq_iff]
    have d := dist 0 i
    have e := dist 1 i
    omega
  · left
    refine ⟨g 0, fun i => ?_⟩
    rw [← eq, A.point.injective.eq_iff]
    have d := dist 0 i
    have e := dist 1 i
    omega

private def reflect (e : ℤ ≃ S) (k : ℤ) : Equiv.Perm S where
  toFun x := e (k - e.symm x)
  invFun x := e (k - e.symm x)
  left_inv x := by simp
  right_inv x := by simp

private theorem reflectAt (e : ℤ ≃ S) (k i : ℤ) :
    reflect e k (e i) = e (k-i) := by simp [reflect]

private theorem mirrorFormula (A : Chart G o u) (a b : ℤ) (f : Equiv.Perm S) :
    Mirror G (A.point a) (A.point b) f ↔ f = reflect A.point (a+b) := by
  constructor
  · rintro ⟨hf, swap, back, ne⟩
    rcases symmetryForms A hf with ⟨k, move⟩ | ⟨k, move⟩
    · rw [move, A.point.injective.eq_iff] at swap back
      have hk : k = 0 := by omega
      exfalso
      apply ne
      ext x
      obtain ⟨i,rfl⟩ := A.point.surjective x
      rw [move, hk, add_zero]
      rfl
    · rw [move, A.point.injective.eq_iff] at swap
      ext x
      obtain ⟨i,rfl⟩ := A.point.surjective x
      rw [move, reflectAt, A.point.injective.eq_iff]
      omega
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      obtain ⟨i,rfl⟩ := A.point.surjective x
      obtain ⟨j,rfl⟩ := A.point.surjective y
      rw [reflectAt, reflectAt, A.edge, A.edge]
      unfold Adj
      omega
    · rw [reflectAt, add_sub_cancel_left]
    · rw [reflectAt, add_sub_cancel_right]
    · intro h
      have fixed (i : ℤ) : a+b-i = i := by
        apply A.point.injective
        rw [← reflectAt, h]
        rfl
      have s := fixed 0
      have t := fixed 1
      omega

private theorem startingChart [Infinite S] (h : Chain G) (x : S) :
    ∃ y, Nonempty (Chart G x y) := by
  obtain ⟨y,_,_,edges⟩ := h.two x
  exact ⟨y,coordinate h ((edges y).mpr (.inl rfl))⟩

/-- No origin is required to define the unique nonidentity mirror exchanging
any two points, even when their midpoint falls in an edge. -/
theorem uniqueMirror [Infinite S] (h : Chain G) (x z : S) :
    ∃! f, Mirror G x z f := by
  obtain ⟨_,⟨A⟩⟩ := startingChart h x
  obtain ⟨a,ha⟩ := A.point.surjective x
  obtain ⟨b,hb⟩ := A.point.surjective z
  rw [← ha, ← hb]
  exact ⟨_, (mirrorFormula A a b _).mpr rfl, fun f hf => (mirrorFormula A a b f).mp hf⟩

/-- In any numbering along the chain, the mirror acts by x - y + z. -/
theorem ternaryFormula (A : Chart G o u) (x y z w : S) :
    ReflectsTo G x y z w ↔
      w = A.point (A.point.symm x - A.point.symm y + A.point.symm z) := by
  obtain ⟨a,rfl⟩ := A.point.surjective x
  obtain ⟨b,rfl⟩ := A.point.surjective z
  obtain ⟨i,rfl⟩ := A.point.surjective y
  simp only [ReflectsTo, mirrorFormula A, exists_eq_left, reflectAt, Equiv.symm_apply_apply]
  have eq : a + b - i = a - i + b := by omega
  rw [eq, eq_comm]

/-- The mirror construction with the origin as middle point is addition
in either numbering. -/
theorem additionByReflection (A : Chart G o u) (x z w : S) :
    ReflectsTo G x o z w ↔ w = A.add x z := by
  have hz : A.point.symm o = 0 := A.point.symm_apply_eq.mpr A.zero.symm
  rw [ternaryFormula A, hz, sub_zero, Chart.add]

private theorem samePlus (A : Chart G o u) (B : Chart G o v) :
    A.add = B.add := by
  funext x z
  exact (additionByReflection B _ _ _).mp ((additionByReflection A _ _ _).mpr rfl)

private theorem mulUnit (A : Chart G o u) (x : S) :
    A.mul u x = x ∧ A.mul x u = x := by
  have hu : A.point.symm u = 1 := A.point.symm_apply_eq.mpr A.one.symm
  simp [Chart.mul,hu]

private theorem fitsChart (A : Chart G o u) : Compatible G o A.add A.mul :=
  ⟨A.next, directionOf A, laws A⟩

/-- Among the point operations satisfying the four recursion rules, one
marked point determines exactly one addition and exactly two multiplications.
The assertion mentions neither coordinates nor the circle nor prime tests. -/
theorem oneMark [Infinite S] (h : Chain G) (o : S) :
    ∃ plus m n : S → S → S, m ≠ n ∧
      (∀ x z w, ReflectsTo G x o z w ↔ w = plus x z) ∧
      ∀ add mul, Compatible G o add mul ↔ add = plus ∧ (mul = m ∨ mul = n) := by
  obtain ⟨x,y,xy,neigh⟩ := h.two o
  obtain ⟨A⟩ := coordinate h ((neigh x).mpr (.inl rfl))
  obtain ⟨B⟩ := coordinate h ((neigh y).mpr (.inr rfl))
  have eq := samePlus A B
  refine ⟨A.add, A.mul, B.mul, ?_, additionByReflection A, ?_⟩
  · intro prod
    have left := (mulUnit A y).1
    rw [prod, (mulUnit B x).2] at left
    exact xy left
  · intro add mul
    constructor
    · rintro ⟨f,hf,law⟩
      rcases (neigh (f o)).mp (hf o).1 with hx | hy
      · obtain ⟨ha,hm⟩ := operationsFromEdge h A hf hx law
        exact ⟨ha, .inl hm⟩
      · obtain ⟨ha,hm⟩ := operationsFromEdge h B hf hy law
        exact ⟨ha.trans eq.symm, .inr hm⟩
    · rintro ⟨rfl, hmul | hmul⟩
      · rw [hmul]
        exact fitsChart A
      · rw [hmul,eq]
        exact fitsChart B

/-- No bead is distinguished by adjacency alone. -/
theorem noPreferredOrigin [Infinite S] (h : Chain G) (x : S) :
    ∃ f, Symmetry G f ∧ f x ≠ x := by
  obtain ⟨y,_,_,edges⟩ := h.two x
  obtain ⟨g,⟨hg,xg,_,_⟩,_⟩ := uniqueMirror h x y
  refine ⟨g,hg,?_⟩
  intro eq
  have edge : G x y := (edges y).mpr (.inl rfl)
  exact h.simple x ((xg.symm.trans eq) ▸ edge)

/-- Even after fixing an origin, one symmetry moves every other point.
In particular neither neighbour is a preferred multiplicative unit. -/
theorem noPreferredUnit [Infinite S] (h : Chain G) (o : S) :
    ∃ f, Symmetry G f ∧ f o = o ∧ ∀ x, x ≠ o → f x ≠ x := by
  obtain ⟨_,⟨A⟩⟩ := startingChart h o
  obtain ⟨f,hw,_⟩ := uniqueMirror h o o
  refine ⟨f,hw.1,hw.2.1,?_⟩
  intro x ne fixed
  have eq := (ternaryFormula A o x o x).mp ⟨f,hw,fixed⟩
  have hz : A.point.symm o = 0 := A.point.symm_apply_eq.mpr A.zero.symm
  have i := congrArg A.point.symm eq
  rw [Equiv.symm_apply_apply,hz] at i
  apply ne
  apply A.point.symm.injective
  omega

end BeadChain
#print axioms BeadChain.directionRigid
#print axioms BeadChain.operationsFromEdge
#print axioms BeadChain.symmetryForms
#print axioms BeadChain.uniqueMirror
#print axioms BeadChain.ternaryFormula
#print axioms BeadChain.additionByReflection
#print axioms BeadChain.oneMark
#print axioms BeadChain.noPreferredOrigin
#print axioms BeadChain.noPreferredUnit
end
end
