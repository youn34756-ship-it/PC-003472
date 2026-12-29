import Matrix
namespace Lens.Rod
variable (r : Rod)
set_option maxHeartbeats 1200000
theorem simple (s : ℝ) : prod (r.left s) (r.hor s) =
    ⟨(s+r.h)*(s+1)+r.j, (s+r.d)*r.a, (s+r.d)*r.e-r.T*s,
      r.x*s*(s+r.h), s*(s+r.h),0,r.y,r.y*r.a,r.y*r.e-s⟩ := by
  have hu : r.x*r.T+r.U+r.W=0 := by unfold T U W; ring
  simp only [prod,plusMul,left,hor,hu,d,j]; congr 1 <;> ring

theorem n00 (s : ℝ) : (r.N s).a = (s-r.L)*(s*(s+r.h)+s+r.d) := by
  rw [N,simple]; simp only [prod,plusMul,disk,right,d]; ring
theorem n10 (s : ℝ) : (r.N s).d = r.x*s*(s+r.h)*(s-r.L) := by
  rw [N,simple]; simp only [prod,plusMul,disk,right]; ring
theorem n20 (s : ℝ) : (r.N s).g = r.y*(s-r.L) := by
  rw [N,simple]; simp only [prod,plusMul,disk,right]; ring
theorem n12 (s : ℝ) : (r.N s).f = -r.W*s*(s+r.h) := by
  rw [N,simple]; simp only [prod,plusMul,disk,right,W]; ring
theorem n11 (s : ℝ) : (r.N s).e =
    s*(s+r.h)*((s-r.L)*(s+r.x^2-1-r.L+r.k)-(r.V+r.W)*r.W) := by
  rw [N,simple]; simp only [prod,plusMul,disk,right,W,k,R]; ring
theorem n22 (s : ℝ) : (r.N s).i = -s^2+(r.k-r.h)*s-r.J := by
  rw [N,simple]; simp only [prod,plusMul,disk,right,k,h,J]; ring
theorem endColumn : (r.N r.L).h = (r.V+r.W)*(r.N r.L).i := by
  rw [N,simple]; simp only [prod,plusMul,disk,right]; ring

def q (s : ℝ) := s*(s+r.h)+(1-r.k)*s+r.J+r.d-r.k
theorem minor (s : ℝ) :
    (r.N s).c*(r.N s).g - (r.N s).a*(r.N s).i =
      s*(s+r.h)*(s-r.L)*r.q s := by
  rw [n20,n00,n22,N,simple]
  simp only [prod,plusMul,disk,right,q,k,d,j,T,J,h]
  ring

theorem lawAux : r.n*(r.b*r.x+r.W*r.y) = (1-r.k)*r.y-r.V*r.x := by
  unfold b m d j T h W k V
  ring

structure Admissible (r : Rod) : Prop where
  nz : r.n ≠ 0
  hp : 0 < r.h
  lp : 0 < r.L
  symmetry : ∀ s : ℝ, sym (r.N s)
  leftEnd : (r.N (-r.h)).i < 0
  rightEnd : 0 < r.q r.L
  innerEnd : r.q 0 ≤ 0
  horizonEnd : r.q (-r.h) ≤ 0
end Lens.Rod
