import Alignment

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
