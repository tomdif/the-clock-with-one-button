import Bridge

/-! Two fair tosses encoded in one four-valued coordinate of the source. -/
open w357961
noncomputable section
namespace ClockWitness.Coins
abbrev site : v642603 := (2,0)
abbrev board : Finset v642603 := {site}
abbrev sample (ω : v257026 v642603) : Fin 4 := ω site
abbrev obs {α : Type} (f : Fin 4 → α) : Part := Setoid.ker fun ω => f (sample ω)
abbrev first : Fin 4 → Fin 2 := ![0,0,1,1]
abbrev second : Fin 4 → Fin 2 := ![0,1,0,1]
abbrev parity : Fin 4 → Fin 2 := ![0,1,1,0]
abbrev both : Fin 4 → Fin 4 := id
abbrev span : ℝ := Real.sqrt (Real.log 2 / 2)

private theorem support {α : Type} (f : Fin 4 → α) : (obs f).w662836 board := by
  intro ω ω' h
  have h' : sample ω = sample ω' :=
    congrFun (show (fun n : board => ω n.val) = (fun n : board => ω' n.val) from h)
      ⟨site, by simp⟩
  exact congrArg f h'

private theorem joint (f g : Fin 4 → Fin 2)
    (h : ∀ i j, f i = f j → g i = g j → i = j) :
    obs f ⊓ obs g = obs both := by
  refine Setoid.ext fun ω ω' => ?_
  change (f (sample ω) = f (sample ω') ∧ g (sample ω) = g (sample ω')) ↔ sample ω = sample ω'
  exact ⟨fun e => h _ _ e.1 e.2, fun e => ⟨congrArg f e, congrArg g e⟩⟩

private theorem entropy {α : Type} (f : Fin 4 → α) :
    w536605 board (obs f) = w932335.H f := by
  let c : board := ⟨site, by simp⟩
  let _ : Unique (↥board) := ⟨⟨c⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.property)⟩
  let e : ((n : board) → Fin (w855532.size n.val)) ≃ Fin 4 :=
    Equiv.piUnique (fun n : board => Fin (w855532.size n.val))
  have ev (i : Fin 4) : sample (v973109 board (e.symm i)) = i := by
    have h : sample (v973109 board (e.symm i)) = (e.symm i) c := by
      unfold sample v973109
      rw [dite_eq_left (show site ∈ board by simp)]
    exact h.trans (e.apply_symm_apply i)
  rw [w253223.w035656, ← w932335.w266719 e.symm (fun a => Quotient.mk (obs f) (v973109 board a))]
  apply w932335.w684151
  intro i j
  simp only [Function.comp_apply, Quotient.eq]
  change f i = f j ↔ f (sample (v973109 board (e.symm i))) = f (sample (v973109 board (e.symm j)))
  rw [ev, ev]

private theorem fair {m : ℕ} (f : Fin 4 → Fin m) (k : ℕ)
    (h : ∀ a, (Finset.univ.filter fun i => f i = a).card = k) (hk : k*m=4) :
    w536605 board (obs f) = Real.log m := by
  rw [entropy]
  have h0 : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hk
  have eq : w932335.H f = Real.log (Fintype.card (Fin m)) := by
    apply w932335.w293663
    intro a
    have eqv : w932335.v780494 (fun i => f i = a) =
        ((Finset.univ.filter fun i => f i = a).card:ℝ) / Fintype.card (Fin 4) := by
      unfold w932335.v780494
      apply congrArg (fun s : Finset (Fin 4) => (s.card:ℝ) / Fintype.card (Fin 4))
      ext i
      simp
    rw [eqv, h a, Fintype.card_fin, Fintype.card_fin]
    have he : (k : ℝ)*m = 4 := by exact_mod_cast hk
    have hm : (m:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    linarith
  simpa using eq

theorem coinTripod (Z : v359527) :
    Tripod Z (tag (obs first)) (tag (obs second)) (tag (obs parity)) (middle (obs both)) span := by
  have hn := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : span^2 = Real.log 2/2 := Real.sq_sqrt (by positivity)
  apply of_partitions Z (I := board) (Real.sqrt_pos.2 (by positivity))
    (support first) (support second) (support parity) (support both)
  · rw [fair first 2 (by decide) rfl, he]
    push_cast
    ring
  · rw [fair second 2 (by decide) rfl, he]
    push_cast
    ring
  · rw [fair parity 2 (by decide) rfl, he]
    push_cast
    ring
  · rw [fair both 1 (by decide) rfl, he]
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    ring
  · exact joint _ _ (by decide)
  · exact joint _ _ (by decide)
  · exact joint _ _ (by decide)

end ClockWitness.Coins
#print axioms ClockWitness.Coins.coinTripod
