import Reduce

namespace Lens.Rod
variable (r : Rod)
set_option maxHeartbeats 3000000

def Q := r.n*r.x+r.y
def factorP := r.n+r.y*(r.a-r.n*r.e)
def size := r.h+r.L
def Y0 := r.h+r.u*r.Q
def Y1 := r.h*r.x-r.f*r.Q
def Y2 := r.h*r.y+(r.L+r.n*r.f)*r.Q
def v0 := -r.size*r.Y0-r.R*r.Y1
def v1 := r.Y1
def v2 := r.size*r.Y2+r.V*r.Y1
def t2 := -(r.T+r.a*r.U)

def corr := -r.u-r.a*r.f+r.e*(r.L+r.n*r.f)
def Z0 := r.size
def Z1 := -r.size*(-r.R-r.a*r.size+r.e*r.V)+r.corr*(-r.n*r.size+r.V)
def Z2 := r.size*r.e-r.corr
def projected := r.Z0-r.a*r.Z1+r.t2*r.Z2

theorem collapse : r.Z0*r.v0 + r.Z1*r.v1 + r.Z2*r.v2 = -(r.h*r.size)^2 := by
  have a : r.Y0-r.a*r.Y1-r.e*r.Y2 = r.h^2 - r.corr*r.Q := by
    unfold Y0 Y1 Y2 corr h Q; ring
  have e : r.n*r.Y1+r.Y2 = r.size*r.Q := by
    unfold Y1 Y2 size Q; ring
  unfold Z0 Z1 Z2 v0 v1 v2
  linear_combination -r.size^2*a - r.size*r.corr*e

theorem rightNumerator (s : ℝ) : r.q s =
    (s+r.n*r.f)*(s+r.h) + r.a*(s*r.x+r.f*r.Q) := by
  unfold q J k d j T h Q; ring

theorem inner : r.q 0 = r.f*r.factorP := by
  unfold q d k h j J T factorP; ring
theorem horizon : r.q (-r.h) = -r.a*r.v1 := by
  rw [rightNumerator]; unfold v1 Y1; ring

/-- Pole data in the Lucietti–Tomlinson normalization.
The last two equalities are symmetry of the right matrix at the horizon pole. -/
structure System (r : Rod) : Prop where
  nz : r.n ≠ 0
  hp : 0 < r.h
  lp : 0 < r.L
  symmetricL : ∀ s, sym (r.N s)
  left : (r.N (-r.h)).i < 0
  right : 0 < r.q r.L
  potential : ∃ d : ℝ, 0 < d ∧ d*r.f = -r.L^2*r.factorP
  horizon : 0 < r.projected
  symmetricR1 : r.v1 = -r.a*r.v0
  symmetricR2 : r.v2 = r.t2*r.v0

variable {r}

theorem toAdmissible (g : System r) : Admissible r := by
  refine ⟨g.nz,g.hp,g.lp,g.symmetricL,g.left,g.right,?_,?_⟩
  · obtain ⟨d,dp,e⟩ := g.potential
    rw [inner]
    apply le_of_mul_le_mul_left _ dp
    rw [← mul_assoc,e]
    nlinarith only [sq_nonneg (r.L*r.factorP)]
  · have a := r.collapse
    rw [g.symmetricR1,g.symmetricR2] at a
    have h : r.projected*r.v0 < 0 := by
      unfold projected
      have b : 0 < r.h*r.size := mul_pos g.hp (add_pos g.hp g.lp)
      linarith only [a,sq_pos_of_ne_zero b.ne']
    have n : r.v0 < 0 := neg_of_mul_neg_right h g.horizon.le
    rw [horizon,g.symmetricR1]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r.a) n.le]
end Lens.Rod
