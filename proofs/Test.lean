import Evidence

/-! The finite witness is necessary. Both error constants are attained. -/
noncomputable section
open CircleIntegerGeometry
namespace Motion

variable {X : Type*} [MetricSpace X]

theorem has_triangle (e : Similar X S1) : ∃ x y z : X, Strict x y z := by
  obtain ⟨x,hx⟩ := e.toHomeomorph.surjective (circleMk (1/3))
  obtain ⟨y,hy⟩ := e.toHomeomorph.surjective (circleMk (-(1/3)))
  obtain ⟨z,hz⟩ := e.toHomeomorph.surjective 0
  have s := circle_has_triangle
  rw [← hx,← hy,← hz] at s
  simp only [Strict,StrictSides,e.factor,← add_div,div_lt_div_iff_of_pos_right e.pos] at s
  exact ⟨x,y,z,s⟩

/-- No integer labels, size assumption, topology beyond the metric, or
designated transformations occur on the right. -/
theorem finite_witness [Nontrivial X] (tr : Travel X) (h : Reach X) (cl : Compose X) :
    (∃ n : Rule X ≃ ℤ, Reads n) ↔ ∃ x y z : X, Strict x y z := by
  constructor
  · intro read
    obtain ⟨e⟩ := (reverse_direction tr h cl).1.mp read
    exact has_triangle e
  rintro ⟨x,y,z,s⟩
  obtain ⟨n,hn,_⟩ := (one_triangle tr h cl s).2.2.1
  exact ⟨n,hn.1⟩

/-- With allowed error 1/4 the collinear points -1,1,0 can give readings
5/4,5/4,7/4. The minimum measured triangle slack is exactly 3/4. -/
theorem boundary_example :
    let ε := (1:ℝ)/4
    let r := (5:ℝ)/4
    let t := (7:ℝ)/4
    |dist (-1 : ℝ) 0 - r| = ε ∧ |dist (1:ℝ) 0 - r| = ε ∧
    |dist (-1:ℝ) 1 - t| = ε ∧ r+r-t = 3*ε ∧
    (∀ c : ℝ, c < 3 → r+c*ε < r+t ∧ t+c*ε < r+r) ∧
    ¬ Strict (-1:ℝ) 1 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,line_has_no_triangle _ _ _⟩
  all_goals first | (intro c hc; constructor <;> linarith) | norm_num [Real.dist_eq]

theorem perimeter_example (e : Similar S1 S1) :
    let x := circleMk (1/3)
    let y := circleMk (-(1/3))
    let ε := (1:ℝ)/48
    let r := (17:ℝ)/48
    |dist x 0 - r| = ε ∧ |dist y 0 - r| = ε ∧ |dist x y - r| = ε ∧
    Margin r r r ε ∧ |e.unit - (r+r+r)| = 3*ε := by
  have one : e.unit = 1 := (calibrated e circle_has_triangle).symm.trans
    (circle_perimeter circle_has_triangle)
  dsimp only
  rw [one,dist_zero_right,dist_zero_right,circleMk_norm_eq_abs (by norm_num),
    circleMk_norm_eq_abs (by norm_num),across (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num [Margin]

#print axioms has_triangle
#print axioms finite_witness
#print axioms boundary_example
#print axioms perimeter_example
end Motion
