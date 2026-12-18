import Readings

open w357961 w357961.w903466 ClockWitness
open scoped NNReal
noncomputable section
namespace BranchContact

abbrev rescale (s r : ℝ) (x : Mark) := x.v563462 (r / s)

theorem resize {Z : v359527} {x y z u : Mark} {s r : ℝ}
    (h : Tripod Z x y z u s) (hr : 0 < r) :
    Tripod Z (rescale s r x) (rescale s r y) (rescale s r z) (rescale s r u) r := by
  have hp := div_pos hr h.pos
  let a : ℝ≥0 := ⟨r/s,hp.le⟩
  have hn : a ≠ 0 := by
    intro e
    have w := congrArg NNReal.toReal e
    exact hp.ne' w
  have ok (q : Mark) (hq : q.v818032) : (rescale s r q).v818032 := by
    obtain ⟨I,hI⟩ := hq
    exact ⟨I,hI.v563462 hp⟩
  have mv (q : Mark) (hq : q.v818032) : Z.F (rescale s r q) = a • Z.F q :=
    Z.w554418.scale a q hn hq
  have e : (a:ℝ) * s = r := div_mul_cancel₀ r h.pos.ne'
  refine ⟨hr, ok _ h.ax, ok _ h.ay, ok _ h.az, ok _ h.au, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [mv _ h.ax, mv _ h.ay, mv _ h.az, mv _ h.au, v039638,
      h.xy, h.yz, h.zx, h.xu, h.yu, h.zu]
    linarith only [e]

abbrev coinX := rescale Coins.span (1/20) (tag (Coins.obs Coins.first))
abbrev coinY := rescale Coins.span (1/20) (tag (Coins.obs Coins.second))
abbrev coinZ := rescale Coins.span (1/20) (tag (Coins.obs Coins.parity))
abbrev coinU := rescale Coins.span (1/20) (middle (Coins.obs Coins.both))

theorem coins (Z : v359527) : Tripod Z coinX coinY coinZ coinU (1/20) :=
  resize (Coins.coinTripod Z) (by norm_num)

end BranchContact
#print axioms BranchContact.coins
