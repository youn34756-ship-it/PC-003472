import Base
namespace Lens
set_option maxHeartbeats 4000000

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ

def plusMul (a b c x y z : ℝ) := a*x+b*y+c*z
def prod (r s : Mat) : Mat :=
  ⟨plusMul r.a r.b r.c s.a s.d s.g, plusMul r.a r.b r.c s.b s.e s.h, plusMul r.a r.b r.c s.c s.f s.i,
   plusMul r.d r.e r.f s.a s.d s.g, plusMul r.d r.e r.f s.b s.e s.h, plusMul r.d r.e r.f s.c s.f s.i,
   plusMul r.g r.h r.i s.a s.d s.g, plusMul r.g r.h r.i s.b s.e s.h, plusMul r.g r.h r.i s.c s.f s.i⟩

def det (r : Mat) :=
  r.a*(r.e*r.i-r.f*r.h)+r.b*(r.f*r.g-r.d*r.i)+r.c*(r.d*r.h-r.e*r.g)
def sym (r : Mat) := r.b = r.d ∧ r.c = r.g ∧ r.h = r.f

theorem detProd (a b : Mat) : det (prod a b) = det a*det b := by
  simp only [prod,det,plusMul]; ring

structure Rod where
  n : ℝ
  x : ℝ
  y : ℝ
  a : ℝ
  e : ℝ
  u : ℝ
  f : ℝ
  L : ℝ

namespace Rod
variable (r : Rod)
def h := 1-r.a*r.x-r.e*r.y
def T := r.e-r.u
def U := -r.e*r.x-r.f
def R := r.a-r.n*r.u
def V := r.a*r.y-r.n*(r.L+r.n*r.f)
def W := r.f+r.x*r.u
def k := 1-r.a*r.x-r.n*r.f
def j := r.T*r.y
def d := r.h+r.j
def m := r.L+r.d
def b := r.m-r.k
def J := r.y*(r.u+r.f*(r.a-r.n*r.e))

-- Minus the product of (s+h) X_L inverse with the elementary row operation.
def left (s : ℝ) : Mat :=
  ⟨s+r.h,0,-r.T,r.x*(s+r.h),s+r.h,-(r.x*r.T+r.U+r.W),0,0,-1⟩
-- s times B_H and (s-L) times B_D.
def hor (s : ℝ) : Mat :=
  ⟨s+1,r.a,r.e,-r.x,s-r.x*r.a,-r.x*r.e,-r.y,-r.y*r.a,s-r.y*r.e⟩
def disk (s : ℝ) : Mat :=
  ⟨s-r.L,-r.u*r.n,-r.u,0,s-r.L-r.f*r.n,-r.f,0,(r.L+r.n*r.f)*r.n,s+r.n*r.f⟩
-- X_R times C and the transposed row operation.
def right (s : ℝ) : Mat := ⟨1,r.x-r.R,0,0,s-r.L,0,0,r.V+r.W,1⟩
def N (s : ℝ) : Mat :=
  prod (prod (r.left s) (r.hor s)) (prod (r.disk s) (r.right s))

theorem determinant (s : ℝ) : det (r.N s) = -(s*(s+r.h)*(s-r.L))^3 := by
  have l : det (r.left s) = -(s+r.h)^2 := by simp only [left,det]; ring
  have g : det (r.hor s) = s^2*(s+r.h) := by simp only [hor,det,h]; ring
  have b : det (r.disk s) = s*(s-r.L)^2 := by simp only [disk,det]; ring
  have m : det (r.right s) = s-r.L := by simp only [right,det]; ring
  rw [N,detProd,detProd,detProd,l,g,b,m]
  ring
end Rod
end Lens
