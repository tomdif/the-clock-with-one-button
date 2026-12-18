import Readings

/-! The experiment is an expression in a single lattice. The arithmetic
coordinates enter only through a model for its six input subobjects. -/
noncomputable section
namespace Incidence

section Order
variable {L : Type*} [Lattice L]

def transfer (H A B Z : L) (V : L) : L :=
  Z ⊔ (H ⊓ ((A ⊓ (H ⊔ V)) ⊔ (B ⊓ (H ⊔ V))))

def reading (length : L → L → ℝ) (H A B X Y Z : L) : ℝ :=
  let F := transfer H A B Z
  length (F X ⊓ F Y) (F (X ⊓ Y))

theorem nested (H A B X Y Z : L) :
    transfer H A B Z (X ⊓ Y) ≤ transfer H A B Z X ⊓ transfer H A B Z Y := by
  have mono : Monotone (transfer H A B Z) := by
    intro x y h
    unfold transfer
    exact sup_le_sup le_rfl (inf_le_inf le_rfl (sup_le_sup
      (inf_le_inf le_rfl (sup_le_sup le_rfl h)) (inf_le_inf le_rfl (sup_le_sup le_rfl h))))
  exact le_inf (mono inf_le_left) (mono inf_le_right)

theorem symmetric (length : L → L → ℝ) (H A B X Y Z : L) :
    reading length H A B X Y Z = reading length H B A X Y Z := by
  have swap : transfer H A B Z = transfer H B A Z := by
    funext V
    unfold transfer
    rw [sup_comm (A ⊓ (H ⊔ V))]
  unfold reading
  rw [swap]

end Order

open w357961 w357961.v747052.Sub BranchContact
universe u
variable {K : Type} [CommRing K] {M : v747052.{u} K}

def row (U : M.Sub Unit) : M.Sub R :=
  U.v345744 (Sum.elim (fun _ => 1) (fun _ => 0))
def col (U : M.Sub Unit) : M.Sub R :=
  U.v345744 (Sum.elim (fun _ => 0) (fun _ => 1))
def slant (a : K) (U : M.Sub Unit) : M.Sub R :=
  U.v345744 (Sum.elim (fun _ => a) (fun _ => 1))
def times (a : K) (U : M.Sub Unit) : M.Sub Unit :=
  U.v345744 (fun _ => a)
abbrev axis (M : v747052.{u} K) : M.Sub R := row ⊤
abbrev graph (M : v747052.{u} K) (a : K) : M.Sub R := slant a ⊤

variable {U V : M.Sub Unit} {v : R → M.W}

theorem memRow : v ∈ (row U).1 ↔
    (fun _ : Unit => v (.inl ())) ∈ U.1 ∧ v (.inr ()) = 0 := by
  rw [row, w972515]
  constructor
  · rintro ⟨w,hw,rfl⟩
    simp [hw]
  · rintro ⟨hw,he⟩
    refine ⟨_,hw,?_⟩
    funext i
    rcases i with ⟨⟩|⟨⟩ <;> simp [he]

theorem memCol : v ∈ (col U).1 ↔
    (fun _ : Unit => v (.inr ())) ∈ U.1 ∧ v (.inl ()) = 0 := by
  rw [col, w972515]
  constructor
  · rintro ⟨w,hw,rfl⟩
    simp [hw]
  · rintro ⟨hw,he⟩
    refine ⟨_,hw,?_⟩
    funext i
    rcases i with ⟨⟩|⟨⟩ <;> simp [he]

theorem memSlant (a : K) : v ∈ (slant a U).1 ↔
    (fun _ : Unit => v (.inr ())) ∈ U.1 ∧ v (.inl ()) = a • v (.inr ()) := by
  rw [slant,w972515]
  constructor
  · rintro ⟨w,hw,rfl⟩
    simp [hw]
  · rintro ⟨hw,he⟩
    refine ⟨_,hw,?_⟩
    funext i
    rcases i with ⟨⟩|⟨⟩ <;> simp [he]

theorem rowInf (U V : M.Sub Unit) : row U ⊓ row V = row (U ⊓ V) := by
  apply w357961.v747052.Sub.ext
  intro v
  simp only [v105341,Submodule.mem_inf,memRow]
  tauto

theorem colInf (U V : M.Sub Unit) : col U ⊓ col V = col (U ⊓ V) := by
  apply w357961.v747052.Sub.ext
  intro v
  simp only [v105341,Submodule.mem_inf,memCol]
  tauto

theorem rowSup (U V : M.Sub Unit) : row U ⊔ row V = row (U ⊔ V) := by
  unfold row v345744
  rw [v732127]

theorem axes : v ∈ (row U ⊔ col V).1 ↔
    (fun _ : Unit => v (.inl ())) ∈ U.1 ∧ (fun _ : Unit => v (.inr ())) ∈ V.1 := by
  rw [v836936, Submodule.mem_sup]
  constructor
  · rintro ⟨r,hr,c,hc,rfl⟩
    rw [memRow] at hr
    rw [memCol] at hc
    simpa only [Pi.add_apply,hr.2,hc.2,zero_add,add_zero] using And.intro hr.1 hc.1
  · rintro ⟨h,g⟩
    refine ⟨Sum.elim (fun _ => v (.inl ())) (fun _ => 0), memRow.mpr ⟨h,rfl⟩,
      Sum.elim (fun _ => 0) (fun _ => v (.inr ())),memCol.mpr ⟨g,rfl⟩,?_⟩
    funext i
    rcases i with ⟨⟩|⟨⟩ <;> simp

theorem restrictGraph (a : K) (U : M.Sub Unit) :
    graph M a ⊓ (axis M ⊔ col U) = slant a U := by
  apply w357961.v747052.Sub.ext
  intro v
  simp only [graph,axis,v105341,Submodule.mem_inf,memSlant,axes,v909321,Submodule.mem_top,true_and]
  exact and_comm


/-- The horizontal cut captures the difference image. -/
theorem cut (a b : K) (U : M.Sub Unit) :
    axis M ⊓ (slant a U ⊔ slant b U) = row (times (b-a) U) := by
  apply w357961.v747052.Sub.ext
  intro v
  rw [v105341,Submodule.mem_inf,v836936,Submodule.mem_sup,memRow (U := times (b-a) U),times,w972515]
  constructor
  · rintro ⟨hh,r,hr,c,hc,rfl⟩
    have e := (memRow.mp hh).2
    rw [Pi.add_apply] at e
    rw [memSlant] at hr hc
    refine ⟨⟨_,hc.1,?_⟩,e⟩
    funext i
    rw [Pi.add_apply,hr.2,hc.2,eq_neg_of_add_eq_zero_left e,smul_neg,sub_smul]
    abel
  · rintro ⟨⟨w,hw,he⟩,hz⟩
    refine ⟨memRow.mpr ⟨Submodule.mem_top,hz⟩,
      Sum.elim (fun _ => a • (-w)) (fun _ => -w), (memSlant a).mpr ⟨U.1.neg_mem hw,rfl⟩,
      Sum.elim (fun _ => b • w) (fun _ => w), (memSlant b).mpr ⟨hw,rfl⟩,?_⟩
    · have hv : v (.inl ()) = (b-a) • w := congrFun he ()
      funext j
      rcases j with i|i
      · change a • (-w) + b • w = v (.inl ())
        rw [hv, smul_neg,sub_smul]
        abel
      · change -w + w = v (.inr ())
        rw [hz,neg_add_cancel]

def imageJoin (n : K) (Z U : M.Sub Unit) := Z ⊔ times n U

theorem transfer_eq (a b : K) (Z U : M.Sub Unit) :
    transfer (axis M) (graph M a) (graph M b) (row Z) (col U) =
      row (imageJoin (b-a) Z U) := by
  rw [transfer, restrictGraph, restrictGraph, cut, rowSup]
  rfl

end Incidence
#print axioms Incidence.nested
#print axioms Incidence.symmetric
#print axioms Incidence.restrictGraph
#print axioms Incidence.transfer_eq
