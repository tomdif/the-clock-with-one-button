import Explorer
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.CharacterModule

/-! One circle, two independent characterizations of the same operations.
The input F need have no algebraic or topological regularity. -/
noncomputable section
open Set Metric CircleIntegerGeometry
namespace Motion

lemma rational_subcircle : ∃ j : AddCircle (1:ℚ) →+ S1, Function.Injective j := by
  let f := circleMk.comp (Rat.castHom ℝ).toAddMonoidHom
  let K := AddSubgroup.zmultiples (1:ℚ)
  have kills : K ≤ f.ker := by
    intro t h
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    change circleMk (((k • (1:ℚ)):ℚ):ℝ) = 0
    simpa [zsmul_eq_mul] using circleMk_intCast k
  let j := QuotientAddGroup.lift K f kills
  refine ⟨j,(injective_iff_map_eq_zero j).mpr ?_⟩
  intro t ht
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective t
  change circleMk (q:ℝ) = 0 at ht
  obtain ⟨k,hk⟩ := (circleMk_eq_zero_iff _).mp ht
  apply (QuotientAddGroup.eq_zero_iff q).mpr
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k,?_⟩
  apply (Rat.cast_injective (α:=ℝ))
  simpa [zsmul_eq_mul] using hk

/-- The endomorphisms of the abstract group fixing zero and killing x
jointly kill exactly the integral multiples of x. -/
theorem annihilator (x t : S1) :
    (∀ g : S1 →+ S1, g x = 0 → g t = 0) ↔ ∃ k : ℤ, k • x = t := by
  constructor
  · intro h
    obtain ⟨j,inj⟩ := rational_subcircle
    let N := AddSubgroup.zmultiples x
    let q := QuotientAddGroup.mk' N
    have qx : q x = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples x)
    apply AddSubgroup.mem_zmultiples_iff.mp
    change t ∈ N
    apply (QuotientAddGroup.eq_zero_iff _).mp
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let l : (S1 ⧸ N) →+ AddCircle (1:ℚ) := c
    apply inj
    rw [map_zero]
    exact h ((j.comp l).comp q) (by rw [AddMonoidHom.comp_apply,qx,map_zero])
  rintro ⟨k,rfl⟩ g e
  rw [map_zsmul,e,smul_zero]

/-- The orbit of one infinite-order point under the abstract endomorphisms
is the entire group. -/
theorem assign_any : ∃ x : S1, Function.Injective (fun n : ℤ => n • x) ∧
    ∀ y : S1, ∃ g : S1 →+ S1, g x = y := by
  let x := circleMk (Real.sqrt 2)
  let : Fact ((0:ℝ)<1) := ⟨one_pos⟩
  have inf : addOrderOf x = 0 := by
    apply AddCircle.denseRange_zsmul_iff.mp
    apply (AddCircle.denseRange_zsmul_coe_iff (a:=Real.sqrt 2) (p:=1)).mpr
    rw [div_one]
    exact irrational_sqrt_two
  have inj : Function.Injective (fun n : ℤ => n • x) :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp inf)
  refine ⟨x,inj,fun y => ?_⟩
  obtain ⟨g,e⟩ := (Module.Baer.of_divisible S1).extension_property_addMonoidHom
    (zmultiplesHom S1 x) inj (zmultiplesHom S1 y)
  have he : g ((1:ℤ) • x) = (1:ℤ) • y := DFunLike.congr_fun e 1
  exact ⟨g,by simpa using he⟩

/-- The commutant in *all functions*, a priori even nonlinear ones. -/
theorem center_circle (F : S1 → S1) :
    (∀ (g : S1 →+ S1) (x : S1), F (g x) = g (F x)) ↔
    ∃! n : ℤ, ∀ x, F x = n • x := by
  constructor
  · intro c
    obtain ⟨x,inj,all⟩ := assign_any
    have zero : F 0 = 0 := c 0 0
    obtain ⟨n,h⟩ := (annihilator x (F x)).mp (fun g k => by rw [← c,k,zero])
    refine ⟨n,fun y => ?_,fun m e => inj ((e x).symm.trans h.symm)⟩
    obtain ⟨g,rfl⟩ := all y
    rw [c,← h,map_zsmul]
  rintro ⟨n,e,_⟩ g x
  rw [e,e,map_zsmul]

#print axioms annihilator
#print axioms assign_any
#print axioms center_circle
end Motion
