import GraphCut

/-! Two exact sequence identities in a dimension lattice. -/
open w357961 w357961.v747052.Sub BranchContact
noncomputable section
namespace Incidence
universe u
variable {K : Type} [CommRing K]

def base {M : v747052.{u} K} (Z X : M.Sub Unit) := row Z ⊔ col X
def tilted {M : v747052.{u} K} (n : K) (Z X Y : M.Sub Unit) :=
  base Z X ⊔ slant n Y

private def tilt (n : K) : Matrix R Unit K :=
  Matrix.of fun i _ => Sum.elim (fun _ => n) (fun _ => 1) i
private def scale (n : K) : Matrix Unit Unit K := Matrix.of fun _ _ => n

private theorem back {M : v747052.{u} K} (n : K) (Z X : M.Sub Unit) :
    (base Z X).v663963 (tilt n) = X ⊓ Z.v663963 (scale n) := by
  apply w357961.v747052.Sub.ext
  intro v
  rw [v205885, base, axes, v105341, Submodule.mem_inf, v205885]
  have e : v089970 M.W (scale n) v = fun _ => n • v () := by
    funext i
    simp [scale,w830422]
  rw [e]
  simp only [w830422, Fintype.sum_unique, tilt, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, one_smul]
  exact and_comm

variable (M : w924590.{u} K)

theorem splitLength (n : K) (Z X Y : M.tov747052.Sub Unit) :
    M.rel (tilted n Z X Y) (base Z X) =
      M.rel (X ⊔ Y) X + M.rel (imageJoin n Z (X ⊓ Y)) Z := by
  have e : M.rel (tilted n Z X Y) (base Z X) =
      M.rel Y (X ⊓ Z.v663963 (scale n)) := by
    unfold tilted
    rw [M.w190774]
    change M.rel (Y.map (tilt n)) _ = _
    rw [M.v817723,back]
  rw [e, imageJoin, M.w190774, M.w190774]
  change _ = _ + M.rel ((X ⊓ Y).map (scale n)) Z
  rw [M.v817723, ← M.w961613 Y (X ⊓ _), ← inf_assoc, inf_comm Y X,
    M.rel_add (B := X ⊓ Y) inf_le_left inf_le_right, M.w961613, inf_comm X Y, M.w961613]

theorem horizontal (U V : M.tov747052.Sub Unit) :
    M.rel (row U) (row V) = M.rel U V := by
  let P : Matrix R Unit K := Matrix.of fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i
  let Q : Matrix Unit R K := Matrix.of fun _ j => Sum.elim (fun _ => 1) (fun _ => 0) j
  have h : Q * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique]
    simp [P,Q]
  change M.rel (U.map P) (V.map P) = _
  rw [M.w399684, v751309 h, sup_bot_eq]

def defect (n : K) (Z X Y : M.tov747052.Sub Unit) : ℝ :=
  (M.rel (imageJoin n Z X ⊓ imageJoin n Z Y) (imageJoin n Z (X ⊓ Y))).toReal

theorem evaluated (a b : K) (Z X Y : M.tov747052.Sub Unit) :
    reading (fun S T => (M.rel S T).toReal) (axis M.tov747052)
      (graph M.tov747052 a) (graph M.tov747052 b) (col X) (col Y) (row Z) =
        defect M (b-a) Z X Y := by
  dsimp only [reading, defect]
  rw [colInf, transfer_eq, transfer_eq, transfer_eq, rowInf, horizontal]

end Incidence
#print axioms Incidence.splitLength
#print axioms Incidence.evaluated

open w357961 w357961.v747052.Sub BranchContact
namespace Incidence
variable {K : Type} [CommRing K] (N : w738040.{u} K)

theorem volSub {ι : Type} [Fintype ι] {S T : N.tov747052.Sub ι}
    (hS : S ∈ N.L ι) (hT : T ∈ N.L ι) (h : T ≤ S) :
    N.w907786 S - N.w907786 T = (N.rel S T).toReal := by
  have eq := w738040.w585891 (N:=N) (ι:=ι) ⟨_,hS⟩ ⟨_,hT⟩
  change N.w907786 S - N.w907786 T = (N.rel S T).toReal - (N.rel T S).toReal at eq
  rwa [N.w644840 h, ENNReal.toReal_zero, sub_zero] at eq

theorem well {Z U : N.tov747052.Sub Unit} (n : K) (hZ : Z ∈ N.L Unit) (hU : U ∈ N.L Unit) :
    imageJoin n Z U ∈ N.L Unit := by
  rw [imageJoin, sup_comm]
  exact N.w429455 _ U hU Z hZ

theorem below (n : K) (Z X Y : N.tov747052.Sub Unit) :
    imageJoin n Z (X ⊓ Y) ≤ imageJoin n Z X ⊓ imageJoin n Z Y := by
  unfold imageJoin times v345744
  exact le_inf (sup_le_sup le_rfl (v146988 _ inf_le_left))
    (sup_le_sup le_rfl (v146988 _ inf_le_right))

/-- The five-term formula is the length of one interval. -/
theorem oneInterval (n : K) {Z X Y : N.tov747052.Sub Unit} (hZ : Z ∈ N.L Unit)
    (hX : X ∈ N.L Unit) (hY : Y ∈ N.L Unit)
    (hb : base Z X ∈ N.L R) (ht : tilted n Z X Y ∈ N.L R)
    (hv : N.w907786 (base Z X) = N.w907786 Z + N.w907786 X) :
    defect N.tow924590 n Z X Y =
      balance (N.w907786 (X ⊔ Y)) (N.w907786 (imageJoin n Z Y))
        (N.w907786 (imageJoin n Z X)) (N.w907786 (imageJoin n Z X ⊔ imageJoin n Z Y))
        (N.w907786 (tilted n Z X Y)) := by
  have hp := (N.L Unit).supClosed hX hY
  have hj := well N n hZ ((N.L Unit).infClosed hX hY)
  have hx := well N n hZ hX
  have hy := well N n hZ hY
  have hxy := (N.L Unit).infClosed hx hy
  have law : N.w907786 (imageJoin n Z X ⊔ imageJoin n Z Y) +
      N.w907786 (imageJoin n Z X ⊓ imageJoin n Z Y) =
      N.w907786 (imageJoin n Z X) + N.w907786 (imageJoin n Z Y) :=
    w738040.w384816 (N:=N) (ι:=Unit) ⟨_,hx⟩ ⟨_,hy⟩
  have h₁ := volSub N ht hb (show base Z X ≤ tilted n Z X Y from le_sup_left)
  have h₂ := volSub N hp hX le_sup_left
  have h₃ := volSub N hj hZ (show Z ≤ imageJoin n Z (X ⊓ Y) from le_sup_left)
  rw [splitLength N.tow924590, ENNReal.toReal_add
    (w738040.w306537 (N:=N) (ι:=Unit) ⟨_,hp⟩ ⟨_,hX⟩)
    (w738040.w306537 (N:=N) (ι:=Unit) ⟨_,hj⟩ ⟨_,hZ⟩),
    ← h₂, ← h₃, hv] at h₁
  unfold balance defect
  rw [← volSub N hxy hj (below N n Z X Y)]
  linarith only [law,h₁]

end Incidence
#print axioms Incidence.oneInterval
