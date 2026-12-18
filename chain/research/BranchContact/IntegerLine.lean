import Mathlib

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
