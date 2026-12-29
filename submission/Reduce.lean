import Signs
import Diamond
namespace Lens.Rod
set_option maxHeartbeats 2200000
variable {r : Rod}

theorem detIdentity {a : Mat} {p q : ℝ} (e : sym a)
    (h : det a = -p^3) (m : a.c*a.g-a.a*a.i=p*q) :
    -a.e*(p*q)+2*a.d*a.f*a.g-a.a*a.f^2-a.d^2*a.i+p^3=0 := by
  unfold det at h
  rw [e.1,e.2.1,e.2.2] at h
  rw [← m,e.2.1]
  linear_combination h

def equation (r : Rod) (s : ℝ) :=
  -((s-r.L)*(s+r.x^2-1-r.L+r.k)-(r.V+r.W)*r.W)*r.q s -
  2*r.x*r.y*r.W*(s-r.L) - (s*(s+r.h)+s+r.d)*r.W^2 -
  r.x^2*(s-r.L)*(r.N s).i + (s*(s+r.h))*(s-r.L)^2

theorem vanishes (g : Admissible r) {s : ℝ} (hs : r.L < s) : r.equation s = 0 := by
  have eq := detIdentity (g.symmetry s) (r.determinant s) (r.minor s)
  rw [n11,n10,n12,n20,n00] at eq
  have h1 := g.lp.trans hs
  have h2 := g.hp
  have h3 := sub_pos.mpr hs
  apply mul_left_cancel₀ (show (s*(s+r.h))^2*(s-r.L) ≠ 0 by positivity)
  unfold equation
  linear_combination eq

noncomputable def ex (r : Rod) :=
  1-r.d-r.j+r.k*r.D+r.b*(1-r.k+r.k*r.z^2)-r.x^2
noncomputable def ey (r : Rod) :=
  r.k*(r.d+r.j)-r.k^2+(1-2*r.k)*r.D+r.k*(r.k+1-r.d-r.j)*r.z^2-2*r.x*r.y*r.z

theorem factor (g : Admissible r) (s : ℝ) :
    r.equation s = (s-r.L)*((s+r.d-r.k)*r.ex+r.b*r.ey) := by
  unfold equation ex ey
  rw [n22,q,(wz g).1,(wz g).2,(calcD g).2.2]
  have e := (calcD g).1
  unfold b m d at e ⊢
  linear_combination ((s-r.L)*(r.k-1)-(r.L+(r.h+r.j)-r.k)*r.z^2*r.k)*e

theorem coefficients (g : Admissible r) : r.ex = 0 ∧ r.ey = 0 := by
  have a (s : ℝ) (hs : r.L < s) : (s+r.d-r.k)*r.ex+r.b*r.ey=0 := by
    have e := vanishes g hs
    rw [factor g] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_pos.mpr hs).ne'
  have l := a (r.L+1) (by linarith)
  have u := a (r.L+2) (by linarith)
  have x : r.ex = 0 := by linarith only [l,u]
  rw [x,mul_zero,zero_add] at l
  exact ⟨x,(mul_eq_zero.mp l).resolve_left (bpos g).ne'⟩

theorem reduction (g : Admissible r) :
    Data r.x r.y r.n r.k r.b r.d r.j r.D r.z := by
  obtain ⟨_,_,hd,hm⟩ := rodsizes g
  obtain ⟨a,b,_⟩ := calcD g
  obtain ⟨x,y⟩ := coefficients g
  refine ⟨kpos g,bpos g,hd,nonnegativeJ g,?_,?_,b,(ends g).1,(ends g).2,?_,?_,?_⟩
  · unfold Rod.b; linarith only [hm]
  · unfold Rod.b; linarith only [a]
  · have e := r.lawAux
    rw [(wz g).1,(wz g).2] at e
    linear_combination e
  · unfold ex at x
    linarith only [x,b]
  · unfold ey at y
    linarith only [y]

theorem spinBound (g : Admissible r) : (|r.x|+|r.y|)^2 < 1+1/|r.n| :=
  diamond (reduction g) g.nz
#print axioms spinBound
end Lens.Rod
