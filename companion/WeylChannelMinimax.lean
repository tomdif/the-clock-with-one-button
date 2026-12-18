/-
Optimal worst-case Bloch-vector approximation of a stretched direction.
The passage from a linear trace-preserving operation to affine coordinates
is external. The lower bound needs only the first affine output coordinate.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WeylChannelMinimax

structure Ray where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2+y^2+z^2=1

structure Out where
  x : ℝ
  y : ℝ
  z : ℝ

def norm (v : ℝ) (r : Ray) : ℝ :=
  Real.sqrt (v^6*r.x^2 + (r.y^2+r.z^2))

def target (v : ℝ) (r : Ray) : Out :=
  ⟨v^3 * r.x/norm v r, r.y/norm v r, r.z/norm v r⟩

def dephase (v : ℝ) (r : Ray) : Out := ⟨r.x,r.y/v,r.z/v⟩

def loss (v : ℝ) (F : Ray → Out) (r : Ray) :=
  let a := target v r
  let b := F r
  (a.x-b.x)^2+(a.y-b.y)^2+(a.z-b.z)^2

def affineFirst (F : Ray → Out) : Prop :=
  ∃ k b c t : ℝ, k ≤ 1 ∧ ∀ r, (F r).x = k*r.x+b*r.y+c*r.z+t

def budget (v : ℝ) := (v^2-1)^2/(v^4+v^2+1)

theorem affine_witness (v : ℝ) : affineFirst (dephase v) :=
  ⟨1,0,0,0,le_rfl,fun r => by simp [dephase]⟩

theorem slope_bound {k t : ℝ} (hp : k+t ≤ 1) (hm : -1 ≤ -k+t) : k ≤ 1 := by
  linarith

theorem dephase_mixture {v : ℝ} (hv : 1 ≤ v) (y : ℝ) :
    let p := (1+1/v)/2
    0 ≤ p ∧ p ≤ 1 ∧ p*y+(1-p)*(-y) = y/v := by
  have hp : 0 < v := by linarith
  have hx : 1/v ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  refine ⟨by positivity,by linarith,?_⟩
  field_simp
  ring

theorem norm_bounds {v : ℝ} (hv : 1 ≤ v) (r : Ray) :
    0 < norm v r ∧ norm v r ≤ v^3 ∧ (norm v r)^2=v^6*r.x^2+(r.y^2+r.z^2) := by
  have h : 1 ≤ v^6 := one_le_pow₀ hv
  have hl : 1 ≤ v^6*r.x^2+(r.y^2+r.z^2) := by
    nlinarith only [r.unit,mul_le_mul_of_nonneg_right h (sq_nonneg r.x)]
  have hu : v^6*r.x^2+(r.y^2+r.z^2) ≤ v^6 := by
    nlinarith only [congrArg (fun a => v^6*a) r.unit,
      mul_le_mul_of_nonneg_right h (sq_nonneg r.y),
      mul_le_mul_of_nonneg_right h (sq_nonneg r.z)]
  have he : (norm v r)^2=v^6*r.x^2+(r.y^2+r.z^2) := Real.sq_sqrt (by linarith)
  have hp : 0 < v := by linarith
  have hn : 0 < norm v r := Real.sqrt_pos.2 (by linarith)
  exact ⟨hn,(sq_le_sq₀ hn.le (by positivity : 0 ≤ v^3)).mp
    (by rw [he]; nlinarith only [hu]),he⟩

set_option maxHeartbeats 900000 in
theorem factor {v d x : ℝ} (hv : 0 < v) (hd : 0 < d)
    (he : d^2=v^6*x^2+(1-x^2)) :
    budget v - (x^2*(v^3/d-1)^2+(1-x^2)*(1/d-1/v)^2) =
    (d-v)^2*(2*v^3-d)/(d*v^2*(v^4+v^2+1)) := by
  unfold budget
  field_simp
  nlinarith only [congrArg (fun a =>
    (-d+v^3-v^2+v)*(-d+v^3+v^2+v)*a) he]

theorem achieved {v : ℝ} (hv : 1 ≤ v) (r : Ray) :
    loss v (dephase v) r ≤ budget v := by
  obtain ⟨hd,hu,he⟩ := norm_bounds hv r
  have hp : 0 < v := by linarith
  have hr : r.y^2+r.z^2=1-r.x^2 := by linarith only [r.unit]
  rw [hr] at he
  have hx : 0 ≤ 2*v^3-norm v r := by linarith
  have h : 0 ≤ budget v - (r.x^2*(v^3/norm v r-1)^2+(1-r.x^2)*(1/norm v r-1/v)^2) := by
    rw [factor hp hd he]
    positivity
  rw [← hr] at h
  apply le_trans _ (sub_nonneg.mp h)
  unfold loss target dephase
  dsimp only
  exact le_of_eq (by ring)

theorem lower_four {v x k b t : ℝ} (hv : 1 ≤ v) (hp : 0 < x)
    (hk : k ≤ 1) (he : x^2*(v^4+v^2+1)=1)
    (h1 : (v^2*x-(k*x+b+t))^2 < budget v)
    (h2 : (v^2*x-(k*x-b+t))^2 < budget v)
    (h3 : (-v^2*x-(-k*x+b+t))^2 < budget v)
    (h4 : (-v^2*x-(-k*x-b+t))^2 < budget v) : False := by
  let a := (v^2-1)*x
  have ha : 0 ≤ a := mul_nonneg (by nlinarith) hp.le
  have hb : budget v = a^2 := by
    unfold budget a
    rw [div_eq_iff (by positivity : 0 < v^4+v^2+1).ne',mul_pow,mul_assoc,he,mul_one]
  have h (z : ℝ) (hz : z^2 < budget v) : -a < z ∧ z < a := by
    rw [hb] at hz
    constructor <;> nlinarith
  obtain ⟨_,s1⟩ := h _ h1
  obtain ⟨_,s2⟩ := h _ h2
  obtain ⟨s3,_⟩ := h _ h3
  obtain ⟨s4,_⟩ := h _ h4
  unfold a at s1 s2 s3 s4
  nlinarith only [s1,s2,s3,s4,mul_le_mul_of_nonneg_right hk hp.le]

theorem four_rays {v : ℝ} (hv : 1 ≤ v) {F : Ray → Out}
    (hf : affineFirst F) : ∃ r, budget v ≤ loss v F r := by
  obtain ⟨k,b,c,t,hk,h⟩ := hf
  let S := v^4+v^2+1
  let x := (Real.sqrt S)⁻¹
  have hs : 1 ≤ S := by unfold S; nlinarith [sq_nonneg (v^2)]
  have hs' : 0 < S := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hw : x^2*S=1 := by unfold x; rw [inv_pow,Real.sq_sqrt hs'.le,inv_mul_cancel₀ hs'.ne']
  have hu : x^2 ≤ 1 := by nlinarith only [hw,mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
  let y := Real.sqrt (1-x^2)
  have hy : x^2+y^2=1 := by unfold y; rw [Real.sq_sqrt (by linarith)]; ring
  by_contra! no
  have rule (X Y : ℝ) (Hx : X^2=x^2) (Hy : Y^2=y^2) :
      (v^2*X-(k*X+b*Y+t))^2 < budget v := by
    let r : Ray := ⟨X,Y,0,by rw [Hx,Hy,hy]; ring⟩
    obtain ⟨hn,_,he⟩ := norm_bounds hv r
    have hn' : norm v r = v := by
      apply (sq_eq_sq₀ hn.le (by linarith : 0 ≤ v)).mp
      rw [he,show r.x=X by rfl,show r.y=Y by rfl,show r.z=0 by rfl,Hx,Hy]
      unfold S at hw
      nlinarith only [hy,congrArg (fun z => (v^2-1)*z) hw]
    have ha := no r
    unfold loss at ha
    dsimp only at ha
    have hz : (target v r).x = v^2*X := by
      change v^3*X/norm v r=_
      rw [hn']
      have : 0 < v := by linarith
      field_simp
    rw [hz,h r,show r.x=X by rfl,show r.y=Y by rfl,show r.z=0 by rfl] at ha
    nlinarith only [ha,sq_nonneg ((target v r).y-(F r).y),
      sq_nonneg ((target v r).z-(F r).z)]
  exact lower_four (b:=b*y) (t:=t) hv hx hk hw (rule x y rfl rfl)
    (by simpa only [mul_neg,← sub_eq_add_neg] using rule x (-y) rfl (neg_sq y))
    (by simpa only [mul_neg,neg_mul] using rule (-x) y (neg_sq x) rfl)
    (by simpa only [mul_neg,neg_mul,← sub_eq_add_neg] using rule (-x) (-y) (neg_sq x) (neg_sq y))

theorem minimax {v : ℝ} (hv : 1 ≤ v) :
    (affineFirst (dephase v) ∧ ∀ r, loss v (dephase v) r / 4 ≤ budget v / 4) ∧
    (∀ F, affineFirst F → ∃ r, budget v / 4 ≤ loss v F r / 4) := by
  refine ⟨⟨affine_witness v,fun r => by linarith only [achieved hv r]⟩,?_⟩
  intro F h
  obtain ⟨r,hr⟩ := four_rays hv h
  exact ⟨r,by linarith only [hr]⟩

/-- For the axis-aligned direction mimic the transverse retention
cannot exceed the reciprocal stretch. -/
theorem retention {x y C : ℝ} (h : x=C*y) (hk : x ≤ 1) (hc : 0 < C) :
    y ≤ 1/C := by rw [le_div_iff₀ hc]; nlinarith

theorem film_retention : 1/(73/65:ℝ) = 65/73 ∧
    ((1+(65/73:ℝ)^2)/2) = 4777/5329 := by norm_num

end UnifiedTheory.Audit.WeylChannelMinimax

#print axioms UnifiedTheory.Audit.WeylChannelMinimax.affine_witness
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.slope_bound
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.dephase_mixture
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.norm_bounds
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.factor
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.achieved
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.lower_four
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.four_rays
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.minimax
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.retention
#print axioms UnifiedTheory.Audit.WeylChannelMinimax.film_retention
