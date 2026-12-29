import Base
namespace Lens
set_option maxHeartbeats 1000000
def B (a v : ℝ) := (a-v)^2 + (1-a)*(1-v)*(1+a+v-3*a*v)

theorem Bpos {a v : ℝ} (hv : 0 ≤ v) (ha : v < a) (hu : a < 1) :
    0 < B a v := by
  have a0 := hv.trans ha.le
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr (ha.trans hu)
  have h3 : 0 < 1 + a + v - 3*a*v := by
    nlinarith only [mul_pos h1 h2, mul_nonneg a0 h2.le, mul_nonneg hv h1.le]
  unfold B
  positivity

theorem highUpper {k d j D w : ℝ} (hk : 1 ≤ k) (hj : 0 ≤ j)
    (hd : j < d) (hu : d < 1) (e : k*D = d*j) (hw : w ≤ k) :
    0 < H k d j D w := by
  have kp : 0 < k := by linarith
  have d0 := hj.trans hd.le
  have u1 := sub_pos.mpr hu
  have u2 := sub_pos.mpr (hd.trans hu)
  have z := sub_nonneg.mpr hk
  apply lowerW _ _ hw
  · have eq : H k d j D k = B d j + 2*(k-1)*(d*(1-j)^2+j*(1-d)^2) +
        (k-1)^2*(d-j)^2 := by
      unfold H B AD P
      linear_combination ((-3*k*D - 3*d*j + 2*d*k + 2*d + 2*j*k + 2*j - 4*k + 2) : ℝ) * e
    rw [eq]
    have := Bpos hj hd hu
    positivity
  · have eq : k*M k d j D k = (1-d)*(1-j)*(1+d*j) +
        (k-1)*(1-d^2+d*j-j^2) + (k-1)^2*(d*(1-d)+j*(1-j)) := by
      unfold M AD P
      linear_combination (k*D + d*j - d - j + k + 1) * e
    have h : 0 ≤ 1-d^2+d*j-j^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd.le) hj,
        mul_nonneg u1.le (show 0 ≤ 1 + d by positivity)]
    apply nonneg_of_mul_nonneg_right _ kp
    rw [eq]
    positivity

theorem lowUpper {k a v w : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hv : 0 ≤ v) (ha : v < a) (hu : a < 1) (hw : w ≤ 1) :
    0 < H k (k*a) (k*v) (k*a*v) w ∧ 0 ≤ M k (k*a) (k*v) (k*a*v) 1 := by
  have a0 := hv.trans ha.le
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr (ha.trans hu)
  have h3 := sub_nonneg.mpr hk1
  have hb := Bpos hv ha hu
  have hm : 0 ≤ M k (k*a) (k*v) (k*a*v) 1 := by
    have eq : M k (k*a) (k*v) (k*a*v) 1 =
        k*((1-a*v)*(1-k+k*(1-a)*(1-v))+2*k^2*a*v*(1-a)*(1-v)) := by
      unfold M AD P; ring
    have : 0 ≤ 1 - a*v := by nlinarith only [mul_nonneg a0 h2.le,hu]
    rw [eq]
    positivity
  refine ⟨lowerW ?_ hm hw, hm⟩
  have eq : H k (k*a) (k*v) (k*a*v) 1 =
      k^2*(B a v + 4*(1-k)*a*v*(1-a)*(1-v)) := by
    unfold H AD P B; ring
  rw [eq]
  positivity
end Lens
