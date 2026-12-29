import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Lens

def P (d j D : ℝ) := 1 - d - j + D
def AD (d j D : ℝ) := d*j + P d j D*D
def H (k d j D w : ℝ) :=
  (P d j D + k + D - P d j D*w)^2 - 4*AD d j D*(1+(k-1)*w)
def M (k d j D w : ℝ) :=
  P d j D*(P d j D+k+D-P d j D*w) + 2*AD d j D*(k-1)
theorem lowerW {k d j D w t : ℝ} (h : 0 < H k d j D t) (m : 0 ≤ M k d j D t)
    (ht : w ≤ t) : 0 < H k d j D w := by
  have e : H k d j D w = H k d j D t + 2*(t-w)*M k d j D t +
      (P d j D*(t-w))^2 := by unfold H M; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht)) m)) (sq_nonneg _)

theorem concave {f : ℝ → ℝ} {l t u a : ℝ}
    (h : (u-l)*f t = (u-t)*f l + (t-l)*f u + a*(u-l)*(t-l)*(u-t))
    (ha : 0 ≤ a) (hl : l ≤ t) (hu : t < u) (fl : 0 ≤ f l) (fu : 0 < f u)
    (edge : t = l → 0 < f l) : 0 < f t := by
  rcases hl.eq_or_lt with he|he
  · exact edge he.symm |>.trans_le (by rw [he])
  have a1 := sub_pos.mpr (he.trans hu)
  have a2 := sub_pos.mpr he
  have a3 := sub_pos.mpr hu
  apply pos_of_mul_pos_right _ a1.le
  rw [h]
  positivity
end Lens
