import Mathlib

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
