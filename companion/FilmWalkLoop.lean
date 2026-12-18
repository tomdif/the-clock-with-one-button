/-
Selected ordered paths of the two-step walk in real and imaginary
components. The path enumeration, measurement interpretation and the
physical source of the link variables are outside this module.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.FilmWalkLoop

/-- Spinor with complex entries a+ib and c+id. -/
structure Spin where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def xp (w : Spin) : Spin :=
  ⟨(w.a+w.c)/2,(w.b+w.d)/2,(w.a+w.c)/2,(w.b+w.d)/2⟩
def xm (w : Spin) : Spin :=
  ⟨(w.a-w.c)/2,(w.b-w.d)/2,(w.c-w.a)/2,(w.d-w.b)/2⟩
def yp (w : Spin) : Spin :=
  ⟨(w.a+w.d)/2,(w.b-w.c)/2,(w.c-w.b)/2,(w.d+w.a)/2⟩
def zp (w : Spin) : Spin := ⟨w.a,w.b,0,0⟩

theorem path_plus (w : Spin) : zp (yp (xm (zp (yp (xp w))))) =
    ⟨(w.a+w.c)/8,(w.b+w.d)/8,0,0⟩ := by
  simp only [zp,yp,xm,xp,Spin.mk.injEq]
  exact ⟨by ring,by ring,trivial,trivial⟩

theorem path_minus (w : Spin) : zp (yp (xp (zp (yp (xm w))))) =
    ⟨(w.a-w.c)/8,(w.b-w.d)/8,0,0⟩ := by
  simp only [zp,yp,xm,xp,Spin.mk.injEq]
  exact ⟨by ring,by ring,trivial,trivial⟩

def port (a b c d : ℝ) (w : Spin) : ℝ :=
  ((a*(w.a+w.c)-b*(w.b+w.d)+c*(w.a-w.c)-d*(w.b-w.d))/8)^2+
  ((b*(w.a+w.c)+a*(w.b+w.d)+d*(w.a-w.c)+c*(w.b-w.d))/8)^2

theorem cosine_port (a b c d : ℝ) (u : a^2+b^2=1) (v : c^2+d^2=1) :
    32*port a b c d ⟨1,0,0,0⟩ - 1 = a*c+b*d := by
  unfold port
  dsimp only
  linarith

theorem sine_port (a b c d r : ℝ) (u : a^2+b^2=1) (v : c^2+d^2=1)
    (h : r^2=1/2) : 32*port a b c d ⟨r,0,0,-r⟩ - 1 = b*c-a*d := by
  have eq : 32*port a b c d ⟨r,0,0,-r⟩ =
      r^2*(a^2+b^2+(c^2+d^2)+2*(b*c-a*d)) := by
    unfold port
    dsimp only
    ring
  rw [eq,h,u,v]
  ring

theorem full_visibility (a b c d : ℝ) (u : a^2+b^2=1) (v : c^2+d^2=1) :
    (a*c+b*d)^2+(b*c-a*d)^2=1 := by
  calc
    _ = (a^2+b^2)*(c^2+d^2) := by ring
    _ = 1 := by rw [u,v,one_mul]

theorem squared_links (a b c d : ℝ) :
    (a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d) = (a*c+b*d)^2-(b*c-a*d)^2 ∧
    (2*a*b)*(c^2-d^2)-(a^2-b^2)*(2*c*d) = 2*(a*c+b*d)*(b*c-a*d) := by
  constructor <;> ring

theorem dark_port (a b : ℝ) : port a b (-a) (-b) ⟨1,0,0,0⟩ = 0 := by
  unfold port
  dsimp only
  ring

theorem gauge_rephase (a b c d x y : ℝ) (h : x^2+y^2=1) :
    (x*a-y*b)*(x*c-y*d)+(x*b+y*a)*(x*d+y*c)=a*c+b*d ∧
    (x*b+y*a)*(x*c-y*d)-(x*a-y*b)*(x*d+y*c)=b*c-a*d := by
  constructor
  · linarith only [congrArg (fun e => (a*c+b*d)*e) h]
  · linarith only [congrArg (fun e => (b*c-a*d)*e) h]

theorem color_defect (a x y z : ℝ) (h : a^2+x^2+y^2+z^2=1) :
    (2*a^2-1)-(a^2-x^2) = -(1-(a^2+x^2)) ∧
    (1-(a^2+x^2))+(1-(a^2+y^2))+(1-(a^2+z^2)) = 2*(x^2+y^2+z^2) := by
  constructor <;> linarith

theorem color_order (x y z a b c : ℝ) :
    (y*c-z*b)^2+(z*a-x*c)^2+(x*b-y*a)^2 =
    (x^2+y^2+z^2)*(a^2+b^2+c^2)-(x*a+y*b+z*c)^2 := by ring

theorem example_order : 2*(4/5:ℝ)^2=32/25 ∧ 1-2*((4/5:ℝ)^2)^2=113/625 := by
  norm_num

theorem rotor_even_odd (m n : ℤ) :
    (2*m=2*n → m=n) ∧ 2*m≠2*n+1 ∧ (2*m+1=2*n+1 → m=n) := by omega

end UnifiedTheory.Audit.FilmWalkLoop

#print axioms UnifiedTheory.Audit.FilmWalkLoop.path_plus
#print axioms UnifiedTheory.Audit.FilmWalkLoop.path_minus
#print axioms UnifiedTheory.Audit.FilmWalkLoop.cosine_port
#print axioms UnifiedTheory.Audit.FilmWalkLoop.sine_port
#print axioms UnifiedTheory.Audit.FilmWalkLoop.full_visibility
#print axioms UnifiedTheory.Audit.FilmWalkLoop.squared_links
#print axioms UnifiedTheory.Audit.FilmWalkLoop.dark_port
#print axioms UnifiedTheory.Audit.FilmWalkLoop.gauge_rephase
#print axioms UnifiedTheory.Audit.FilmWalkLoop.color_defect
#print axioms UnifiedTheory.Audit.FilmWalkLoop.color_order
#print axioms UnifiedTheory.Audit.FilmWalkLoop.example_order
#print axioms UnifiedTheory.Audit.FilmWalkLoop.rotor_even_odd
