import Transport
import Cutoff

/-! Input order z, x, y. The rank-two test has columns (1,0), (0,1), (n,1). -/
open w357961 w357961.w911996 ClockWitness
noncomputable section
namespace BranchContact

abbrev R := Unit ⊕ Unit
abbrev C := Unit ⊕ Bool

def line (x y z : Mark) (n : ℕ) (k : ℝ) : Test Unit C :=
  ⟨fun _ => Sum.elim (fun _ => 1) (fun _ => (n:ℤ)),
   Sum.elim (fun _ => z) (fun b => if b then y else x),
   Sum.elim (fun _ => 0) (fun _ => k)⟩

def single (z : Mark) (k : ℝ) : Test Unit Unit :=
  v930599 (fun _ => z) (fun _ => k)

def plane (x y z : Mark) (n : ℕ) (k : ℝ) : Test R C :=
  (single z 0).v108763 (fun _ b => if b then (n:ℤ) else 0) (v224196 x k y k)

def score (Z : v359527) (p : Nat.Primes) (x y z : Mark) (n : ℕ) (k : ℝ) :=
  balance (Z.Δ p.val (v224196 x k y k)) (Z.Δ p.val (MixedPrice.test z y n k))
    (Z.Δ p.val (MixedPrice.test z x n k)) (Z.Δ p.val (line x y z n k))
    (Z.Δ p.val (plane x y z n k))

variable {Z : v359527} {x y z u : Mark} {s : ℝ} (h : Tripod Z x y z u s)

theorem goodSingle (hx : x.v818032) (k : ℝ) : Good (single x k) :=
  w120854 (fun _ => hx) _

include h

theorem goodLine (n : ℕ) (k : ℝ) : Good (line x y z n k) := by
  constructor
  · rintro (_|b)
    · exact h.az
    · cases b
      · exact h.ax
      · exact h.ay
  · exact fun _ => ⟨.inl (),fun _ => by simp [line]⟩

theorem goodPlane (n : ℕ) (k : ℝ) : Good (plane x y z n k) := by
  refine (goodSingle h.az 0).v108763 (w372783 h.ax h.ay k k).1 ?_
  exact fun _ => ⟨false, fun _ => by simp [v224196], fun _ => rfl⟩

omit h in
theorem pair (Z : v359527) (p : Nat.Primes) (hx : x.v818032) (hy : y.v818032) (t : ℝ) :
    Z.Δ p.val (v908891 x y t) = t + call (dist (Z.F x) (Z.F y)) t :=
  directed Z (some p) hx hy t

omit h in
theorem reverseCall (Z : v359527) (p : Nat.Primes) (hx : x.v818032) (hy : y.v818032) (t : ℝ) :
    t + call (dist (Z.F x) (Z.F y)) t = call (dist (Z.F x) (Z.F y)) (-t) := by
  have f := (Z.model.w025881 p.2).w727006
  have hh := f.w292087 hx hy 0 t
  rw [f.w893381 hx hy, f.w893381 hy hx, sub_zero, zero_sub, pair Z p hx hy,
    pair Z p hy hx, dist_comm (Z.F y) (Z.F x)] at hh
  linarith

theorem firstPair (p : Nat.Primes) (t : ℝ) :
    Z.Δ p.val (v224196 x t y t) = call (2*s) 0 + t := by
  rw [(Z.model.w025881 p.2).w727006.w893381 h.ax h.ay, sub_self,
    pair Z p h.ax h.ay, h.xy, zero_add]

theorem expanded (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) (k : ℝ) :
    let t := k - nu p n
    score Z p x y z n k =
    call (2*s) 0 + k + 2*(t + call (2*s) t) -
    Z.Δ p.val (line x y z n k) - Z.Δ p.val (plane x y z n k) := by
  dsimp only [score, balance, nu]
  rw [firstPair h, MixedPrice.shift Z h.az h.ay p hn, MixedPrice.shift Z h.az h.ax p hn,
    w083745.w773961 Z h.az h.ay, w083745.w773961 Z h.az h.ax,
    dist_comm (Z.F z) (Z.F y), h.yz, h.zx]
  change _ + (_ + call _ _) + (_ + call _ _) - _ - _ = _
  ring

end BranchContact
#print axioms BranchContact.expanded
