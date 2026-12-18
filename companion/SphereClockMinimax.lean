/-
Sharp global angular minimax for the clock stretch on the actual
unit sphere in R^4. Coordinates avoid any choice of spherical chart.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.SphereClockMinimax

structure Point where
  a : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  unit : a^2 + x^2 + y^2 + z^2 = 1

def dot (u v : Point) : ℝ := u.a*v.a+u.x*v.x+u.y*v.y+u.z*v.z
def angle (u v : Point) : ℝ := Real.arccos (dot u v)
def rigid (T : Point → Point) : Prop := ∀ u v, angle (T u) (T v) = angle u v

theorem dot_abs (u v : Point) : -1 ≤ dot u v ∧ dot u v ≤ 1 := by
  unfold dot
  constructor
  · nlinarith only [u.unit,v.unit,sq_nonneg (u.a+v.a),sq_nonneg (u.x+v.x),
      sq_nonneg (u.y+v.y),sq_nonneg (u.z+v.z)]
  · nlinarith only [u.unit,v.unit,sq_nonneg (u.a-v.a),sq_nonneg (u.x-v.x),
      sq_nonneg (u.y-v.y),sq_nonneg (u.z-v.z)]

theorem rigid_dot {T : Point → Point} (h : rigid T) (u v : Point) :
    dot (T u) (T v) = dot u v := by
  have q := congrArg Real.cos (h u v)
  unfold angle at q
  rwa [Real.cos_arccos (dot_abs _ _).1 (dot_abs _ _).2,
    Real.cos_arccos (dot_abs _ _).1 (dot_abs _ _).2] at q

def spatial (u : Point) := u.x^2+u.y^2+u.z^2
def scale (l s : ℝ) (u : Point) := 1+l*spatial u/(spatial u+s^2)
def denom (u : Point) (c : ℝ) :=
  if spatial u = 0 then 1 else Real.sqrt ((c^2*u.x^2+u.y^2+u.z^2)/spatial u)

theorem spatial_bounds (u : Point) : 0 ≤ spatial u ∧ spatial u ≤ 1 := by
  unfold spatial
  constructor
  · positivity
  · nlinarith only [u.unit,sq_nonneg u.a]

theorem scale_range {l s : ℝ} (hl : 0 ≤ l) (hs : 0 < s) (u : Point) :
    1 ≤ scale l s u ∧ scale l s u ≤ 1+l/(1+s^2) := by
  obtain ⟨hr,hm⟩ := spatial_bounds u
  unfold scale
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ l*s^2 by positivity)]

theorem denominator (u : Point) {c : ℝ} (hc : 1 ≤ c) :
    0 < denom u c ∧ (denom u c)^2 * spatial u = c^2*u.x^2+u.y^2+u.z^2 := by
  unfold denom
  split
  next h =>
    have hu : u.x^2 = 0 := by
      unfold spatial at h
      nlinarith only [h,sq_nonneg u.x,sq_nonneg u.y,sq_nonneg u.z]
    have hz : u.y^2 + u.z^2 = 0 := by unfold spatial at h; linarith
    rw [h,hu]
    constructor <;> linarith
  next h =>
    have hr := lt_of_le_of_ne (spatial_bounds u).1 (Ne.symm h)
    have hp : 0 < c^2*u.x^2+u.y^2+u.z^2 := by
      unfold spatial at hr
      nlinarith only [hr,mul_le_mul_of_nonneg_right
        (show 1 ≤ c^2 by nlinarith) (sq_nonneg u.x)]
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hr.ne']
    exact ⟨by positivity,rfl⟩

def move (u : Point) (c : ℝ) (hc : 1 ≤ c) : Point where
  a := u.a
  x := c*u.x/denom u c
  y := u.y/denom u c
  z := u.z/denom u c
  unit := by
    obtain ⟨hp,he⟩ := denominator u hc
    have hu : u.a^2 + spatial u = 1 := by unfold spatial; linarith only [u.unit]
    simp only [div_pow,mul_pow]
    rw [add_assoc,add_assoc,← add_div,← add_div,← add_assoc,← he]
    field_simp
    exact hu

def clock (l s : ℝ) (hl : 0 ≤ l) (hs : 0 < s) (u : Point) :=
  move u (scale l s u) (scale_range hl hs u).1

theorem cosine_identity (u : Point) {c : ℝ} (hc : 1 ≤ c) :
    dot u (move u c hc) =
      u.a^2 + spatial u * ((c + (denom u c)^2) / ((1+c)*denom u c)) := by
  obtain ⟨hp,he⟩ := denominator u hc
  have hp' : 0 < 1+c := by linarith
  change u.a*u.a+u.x*(c*u.x/denom u c)+u.y*(u.y/denom u c)+
    u.z*(u.z/denom u c) = _
  field_simp
  unfold spatial at *
  nlinarith only [he]

theorem worst_cosine {c d b : ℝ} (hc : 1 ≤ c) (hd : 0 < d)
    (hb : 1 ≤ b) (hu : c ≤ b^2) :
    2*b/(1+b^2) ≤ (c+d^2)/((1+c)*d) := by
  have hp : 0 < 1+c := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ (b^2-c)*(c-1) :=
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc)
  have eq : (c+d^2)*(1+b^2)-2*b*((1+c)*d) =
      (b*d-c)^2 + (d-b)^2 + (b^2-c)*(c-1) := by ring
  linarith only [eq,h,sq_nonneg (b*d-c),sq_nonneg (d-b)]

theorem upper (u : Point) {c b : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b) (hu : c ≤ b^2) :
    angle u (move u c hc) ≤ Real.arccos (2*b/(1+b^2)) := by
  apply Real.arccos_le_arccos
  rw [cosine_identity]
  have h := worst_cosine hc (denominator u hc).1 hb hu
  have hw : 2*b/(1+b^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b-1)]
  have hz : u.a^2 + spatial u = 1 := by unfold spatial; linarith only [u.unit]
  nlinarith only [mul_le_mul_of_nonneg_left h (spatial_bounds u).1,
    mul_le_mul_of_nonneg_left hw (sq_nonneg u.a),
    congrArg (fun a => a*(2*b/(1+b^2))) hz]

/-- Two equatorial witnesses, written with an arbitrary transverse sign. -/
def mark (p q : ℝ) (h : p^2+q^2=1) : Point := ⟨0,p,q,0,by simpa using h⟩

theorem swap_coordinates {p q b y : ℝ} (hp : 0 < p) (hb : 1 ≤ b)
    (hq : q=b*p) (hy : y^2=q^2) (h : p^2+y^2=1)
    {c : ℝ} (hc : 1 ≤ c) (he : c=b^2) :
    let w := move (mark p y h) c hc
    w.a = 0 ∧ w.x = q ∧ w.y = y/b ∧ w.z = 0 := by
  have hb' : 0 < b := by linarith
  have hr : spatial (mark p y h) = 1 := by simp [spatial,mark,h]
  have hd : denom (mark p y h) c = b := by
    obtain ⟨hd,hh⟩ := denominator (mark p y h) hc
    rw [hr,mul_one] at hh
    rw [show c^2 = (b^2)^2 by rw [he]] at hh
    simp only [mark,hy,hq] at hh
    have he' : p^2 + (b*p)^2 = 1 := by rw [hy,hq] at h; exact h
    have hd' : (denom (mark p y h) c)^2 = b^2 := by
      unfold mark
      rw [hh]
      nlinarith only [congrArg (fun x => b^2*x) he']
    exact (sq_eq_sq₀ hd.le hb'.le).mp hd'
  change 0 = (0:ℝ) ∧ c*p/denom (mark p y h) c = q ∧
    y/denom (mark p y h) c = y/b ∧ 0/denom (mark p y h) c = 0
  rw [hd,he,hq]
  refine ⟨rfl,?_,rfl,zero_div _⟩
  field_simp

theorem sum_projection (a b : Point) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hn : p^2+q^2=1) (h : dot a b=p^2-q^2) :
    a.x+b.x ≤ 2*p ∧ a.y-b.y ≤ 2*q := by
  unfold dot at h
  have hx : (a.x+b.x)^2 ≤ (2*p)^2 := by
    nlinarith only [a.unit,b.unit,h,hn,sq_nonneg (a.a+b.a),sq_nonneg (a.y+b.y),
      sq_nonneg (a.z+b.z)]
  have hy : (a.y-b.y)^2 ≤ (2*q)^2 := by
    nlinarith only [a.unit,b.unit,h,hn,sq_nonneg (a.a-b.a),sq_nonneg (a.x-b.x),
      sq_nonneg (a.z-b.z)]
  constructor <;> nlinarith

theorem force_miss {p q b : ℝ} (hp : 0 < p) (hb : 1 ≤ b)
    (hq : q=b*p) (hn : p^2+q^2=1)
    {l s : ℝ} (hl : 0 ≤ l) (hs : 0 < s) (he : 1+l/(1+s^2)=b^2)
    {T : Point → Point} (ht : rigid T) :
    ∃ u, Real.arccos (2*b/(1+b^2)) ≤ angle (T u) (clock l s hl hs u) := by
  have hb' : 0 < b := by linarith
  have hq' : 0 < q := hq.symm ▸ mul_pos hb' hp
  have hm : p^2 + (-q)^2 = 1 := by simpa using hn
  let u := mark p q hn
  let v := mark p (-q) hm
  have eq : dot (T u) (T v) = p^2-q^2 := by
    rw [rigid_dot ht]
    simp [u,v,mark,dot]
    ring
  obtain ⟨hx,hy⟩ := sum_projection _ _ hp hq' hn eq
  have cu : scale l s u = b^2 := by simp [scale,spatial,u,mark,hn,he]
  have cv : scale l s v = b^2 := by simp [scale,spatial,v,mark,hn,he]
  obtain ⟨ha,hc,hd,hf⟩ := swap_coordinates hp hb hq rfl hn (scale_range hl hs u).1 cu
  obtain ⟨hg,hh,hi,hj⟩ := swap_coordinates hp hb hq (neg_sq q) hm (scale_range hl hs v).1 cv
  have hsum : dot (T u) (clock l s hl hs u) + dot (T v) (clock l s hl hs v) ≤
      2*(2*b/(1+b^2)) := by
    have hval : 2*b/(1+b^2)=2*p*q := by
      rw [div_eq_iff (by positivity : 1+b^2 ≠ 0)]
      rw [hq] at hn ⊢
      nlinarith only [congrArg (fun t => 2*b*t) hn]
    unfold clock dot
    rw [ha,hc,hd,hf,hg,hh,hi,hj,hval,neg_div,
      show q/b=p by rw [hq];field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left hx hq'.le,mul_le_mul_of_nonneg_left hy hp.le]
  by_cases h : dot (T u) (clock l s hl hs u) ≤ 2*b/(1+b^2)
  · exact ⟨u,Real.arccos_le_arccos h⟩
  · exact ⟨v,Real.arccos_le_arccos (by linarith)⟩

theorem sharp_error {l s : ℝ} (hl : 0 ≤ l) (hs : 0 < s) :
    let R := Real.arcsin (l/(2*(1+s^2)+l))
    (∀ u, angle u (clock l s hl hs u) ≤ R) ∧
    (∀ T, rigid T → ∃ u, R ≤ angle (T u) (clock l s hl hs u)) := by
  let b := Real.sqrt (1+l/(1+s^2))
  have he : 1+l/(1+s^2) = b^2 := (Real.sq_sqrt (by positivity)).symm
  have hb : 1 ≤ b := by
    have h : 0 ≤ b := Real.sqrt_nonneg _
    nlinarith only [h,he,show 0 ≤ l/(1+s^2) by positivity]
  have hb' : 0 < b := by linarith
  let p := (Real.sqrt (1+b^2))⁻¹
  have hp : 0 < p := by unfold p; positivity
  have hn : p^2+(b*p)^2=1 := by
    unfold p
    rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have ha : Real.arcsin (l/(2*(1+s^2)+l)) = Real.arccos (2*b/(1+b^2)) := by
    rw [Real.arcsin_eq_arccos (by positivity)]
    congr 1
    have hid : l/(2*(1+s^2)+l) = (b^2-1)/(1+b^2) := by
      rw [← he]
      field_simp
      ring
    rw [hid,show 1-((b^2-1)/(1+b^2))^2=(2*b/(1+b^2))^2 by field_simp;ring,
      Real.sqrt_sq (by positivity)]
  dsimp only
  rw [ha]
  constructor
  · intro u
    exact upper u (scale_range hl hs u).1 hb ((scale_range hl hs u).2.trans_eq he)
  · intro T ht
    exact force_miss hp hb rfl hn hl hs he ht

theorem film_value :
    (1/8:ℝ)/(2*(1+(1/8:ℝ)^2)+1/8) = 4/69 ∧
    1+(1/8:ℝ)/(1+(1/8:ℝ)^2) = 73/65 := by norm_num

end UnifiedTheory.Audit.SphereClockMinimax

#print axioms UnifiedTheory.Audit.SphereClockMinimax.dot_abs
#print axioms UnifiedTheory.Audit.SphereClockMinimax.rigid_dot
#print axioms UnifiedTheory.Audit.SphereClockMinimax.spatial_bounds
#print axioms UnifiedTheory.Audit.SphereClockMinimax.scale_range
#print axioms UnifiedTheory.Audit.SphereClockMinimax.denominator
#print axioms UnifiedTheory.Audit.SphereClockMinimax.cosine_identity
#print axioms UnifiedTheory.Audit.SphereClockMinimax.worst_cosine
#print axioms UnifiedTheory.Audit.SphereClockMinimax.upper
#print axioms UnifiedTheory.Audit.SphereClockMinimax.swap_coordinates
#print axioms UnifiedTheory.Audit.SphereClockMinimax.sum_projection
#print axioms UnifiedTheory.Audit.SphereClockMinimax.force_miss
#print axioms UnifiedTheory.Audit.SphereClockMinimax.sharp_error
#print axioms UnifiedTheory.Audit.SphereClockMinimax.film_value
