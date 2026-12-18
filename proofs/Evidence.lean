import Triangle

/-! A finite witness and a sharp error margin for the global classification. -/
noncomputable section
open CircleIntegerGeometry
namespace Motion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The central statement. The triangle supplies both nontriviality and the
entire circumference. Distances between all other states are then constrained. -/
theorem one_triangle (tr : Travel X) (h : Reach X) (cl : Compose X)
    {x y z : X} (tri : Strict x y z) :
    (∃ e : Similar X S1, e.unit = perimeter x y z) ∧
    CompactSpace X ∧ Arithmetic X ∧
    (∀ a b c : X, Strict a b c → perimeter a b c = perimeter x y z) := by
  have pos : 0 < dist x z := StrictSides.pos tri
  let : Nontrivial X := ⟨x,z,dist_pos.mp pos⟩
  rcases dichotomy tr h cl with ⟨⟨e⟩,_⟩|⟨⟨e⟩,_,_,kc,ar⟩
  · apply False.elim
    apply line_has_no_triangle (e x) (e y) (e z)
    simpa only [Strict,e.dist_eq] using
      (show StrictSides (dist x z) (dist y z) (dist x y) from tri)
  exact ⟨⟨e,(calibrated e tri).symm⟩,kc,ar,
    fun _ _ _ t => (calibrated e t).trans (calibrated e tri).symm⟩

theorem same_triangle (tx : Travel X) (hx : Reach X) (cx : Compose X)
    (ty : Travel Y) (hy : Reach Y) (cy : Compose Y)
    {x y z : X} {u v w : Y} (a : Strict x y z) (b : Strict u v w)
    (eq : perimeter x y z = perimeter u v w) : Nonempty (X ≃ᵢ Y) := by
  obtain ⟨⟨f,hf⟩,_⟩ := one_triangle tx hx cx a
  obtain ⟨⟨g,hg⟩,_⟩ := one_triangle ty hy cy b
  let e := f.toHomeomorph.trans g.toHomeomorph.symm
  refine ⟨⟨e.toEquiv,Isometry.of_dist_eq ?_⟩⟩
  intro i j
  change dist (e i) (e j) = dist i j
  apply (div_left_inj' g.pos.ne').mp
  rw [← g.factor]
  simp only [e,Homeomorph.trans_apply,g.toHomeomorph.apply_symm_apply,f.factor,hf,hg,eq]

def Margin (r s t ε : ℝ) :=
  r + 3*ε < s+t ∧ s + 3*ε < r+t ∧ t + 3*ε < r+s

theorem noisy_triangle (tr : Travel X) (h : Reach X) (cl : Compose X)
    {x y z : X} {r s t ε : ℝ}
    (hr : |dist x z - r| ≤ ε) (hs : |dist y z - s| ≤ ε) (ht : |dist x y - t| ≤ ε)
    (safe : Margin r s t ε) :
    Arithmetic X ∧ ∃ e : Similar X S1, |e.unit - (r+s+t)| ≤ 3*ε := by
  obtain ⟨l1,u1⟩ := abs_le.mp hr
  obtain ⟨l2,u2⟩ := abs_le.mp hs
  obtain ⟨l3,u3⟩ := abs_le.mp ht
  obtain ⟨a,b,c⟩ := safe
  have tri : Strict x y z := by unfold Strict StrictSides; constructor <;> [skip; constructor] <;> linarith
  obtain ⟨⟨e,he⟩,_,ar,_⟩ := one_triangle tr h cl tri
  refine ⟨ar,e,?_⟩
  rw [he,perimeter,abs_le]
  constructor <;> linarith

#print axioms one_triangle
#print axioms same_triangle
#print axioms noisy_triangle
end Motion
