import Roots
namespace Lens
set_option maxHeartbeats 1200000

structure Data (x y n k b d j D z : ℝ) : Prop where
  kp : 0 < k
  bp : 0 < b
  gap : j < d
  jn : 0 ≤ j
  dm : d < k+b
  prod : (k+b)*D = d*j
  ysq : y^2 = k*D
  E : 0 ≤ k-d-k*j+k*D
  F : 0 ≤ k-j-k*d+k*D
  law : n*b*(x+z*y) = (1-k)*y-k*z*x
  xx : x^2 = 1-d-j+y^2+b*(1-k+k*z^2)
  xy : 2*x*y*z = k*(d+j)-k^2+(1-2*k)*D + k*(k+1-d-j)*z^2

variable {x y n k b d j D z : ℝ}
def cap (k z : ℝ) := 1-k+k*z^2
def mass (k b d j D : ℝ) := P d j D + k + b

theorem Data.mass_gt (h : Data x y n k b d j D z) : 1 < mass k b d j D := by
  have l := mul_pos (sub_pos.mpr h.dm) (sub_pos.mpr (h.gap.trans h.dm))
  have kp := h.kp
  have bp := h.bp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ k+b by positivity)
  unfold mass P
  linarith only [h.prod,l]

theorem Data.first (h : Data x y n k b d j D z) :
    (x+z*y)^2 = cap k z * mass k b d j D := by
  unfold cap mass P
  linear_combination h.xx + h.xy + (1+z^2)*h.ysq

theorem Data.second (h : Data x y n k b d j D z) :
    2*z*y*(x+z*y) = cap k z*(P d j D+k+D)-P d j D := by
  unfold cap P
  linear_combination h.xy + 2*z^2*h.ysq

theorem Data.third (h : Data x y n k b d j D z) :
    ((1-k)*y-k*z*x)^2 =
      cap k z * (k^2 * mass k b d j D - k^2*(1+b*(1-z^2))) := by
  unfold cap mass P
  linear_combination k^2*z^2*h.xx - (1-k)*k*h.xy + ((1-k)^2+k^2*z^2)*h.ysq

theorem Data.cap_nn (h : Data x y n k b d j D z) : 0 ≤ cap k z := by
  have a := h.first
  have b' := h.mass_gt
  exact nonneg_of_mul_nonneg_left (a ▸ sq_nonneg (x+z*y)) (by linarith : 0 < mass k b d j D)

theorem Data.isRoot (h : Data x y n k b d j D z) (w : ℝ) (hw : cap k z * w = 1) :
    H k d j D w = 0 := by
  have he : P d j D+k+D-P d j D*w = 2*z*y*(x+z*y)*w := by
    rw [h.second, sub_mul, mul_right_comm (cap k z), hw]
    ring
  have hz : z^2*k*w=1+(k-1)*w := by
    unfold cap at hw
    linarith
  have hm : AD d j D = D * mass k b d j D := by
    unfold AD mass
    linear_combination -h.prod
  unfold H
  rw [he,hm]
  calc
    _ = 4*(z^2*k*w)*D*(cap k z*w)*mass k b d j D -
        4*(D*mass k b d j D)*(1+(k-1)*w) := by
      rw [mul_pow, mul_pow, h.first, mul_pow, h.ysq]
      ring
    _ = 0 := by rw [hz,hw]; ring

theorem Data.size (h : Data x y n k b d j D z) :
    0 ≤ D ∧ k*D ≤ d*j ∧ d ≤ 1 ∧ d ≤ k := by
  have kp := h.kp
  have bp := h.bp
  have hj := h.jn
  have hd := hj.trans h.gap.le
  have dn := nonneg_of_mul_nonneg_right
    (h.prod.symm ▸ mul_nonneg hd hj : 0 ≤ (k+b)*D) (by positivity : 0 < k+b)
  have a : k*D ≤ d*j := by nlinarith only [h.prod,mul_nonneg bp.le dn]
  have g : D ≤ j := by
    apply le_of_mul_le_mul_left _ (show 0 < k+b by positivity)
    rw [h.prod]
    exact mul_le_mul_of_nonneg_right h.dm.le hj
  have l : d ≤ k := by linarith only [h.E,mul_le_mul_of_nonneg_left g kp.le]
  have p : 0 ≤ (k-j)*(1-d) := by linarith only [h.F,a]
  exact ⟨dn,a,sub_nonneg.mp (nonneg_of_mul_nonneg_right p (sub_pos.mpr (h.gap.trans_le l))),l⟩
end Lens
