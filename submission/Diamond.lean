import Momentum
namespace Lens
variable {x y n k b d j D z : ℝ}

theorem Data.limit (h : Data x y n k b d j D z) :
    cap k z ≤ 1 ∧ k * cap k z ≤ 1 := by
  have kp := h.kp
  have bp := h.bp
  have dp := h.jn.trans_lt h.gap
  obtain ⟨dn,_,du,dk⟩ := h.size
  rcases h.jn.eq_or_lt with j0|jp
  · have dz : D = 0 := by
      apply (mul_eq_zero.mp (show (k+b)*D = 0 by rw [h.prod, ← j0, mul_zero])).resolve_left
      positivity
    have yz : y = 0 := by nlinarith only [show y^2 = 0 by rw [h.ysq,dz,mul_zero]]
    have e := h.xy
    rw [← j0, yz, dz] at e
    have q : (k+1-d)*cap k z = 1-d := by
      unfold cap
      linarith only [e]
    have r : 0 < k+1-d := by linarith
    constructor
    · apply le_of_mul_le_mul_left _ r
      linarith only [q,kp]
    · apply le_of_mul_le_mul_left _ r
      rw [mul_left_comm, q]
      nlinarith only [du, mul_pos kp dp]
  rcases h.cap_nn.eq_or_lt with z0|zc
  · rw [← z0,mul_zero]; exact ⟨zero_le_one,zero_le_one⟩
  have hp : 0 < D := pos_of_mul_pos_right
    (by rw [h.prod]; exact mul_pos dp jp : 0 < (k+b)*D) (by positivity)
  have up : k*D < d*j := by linarith only [h.prod,mul_pos bp hp]
  have hs : D < j := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ k+b by positivity)
    rw [h.prod]
    exact mul_lt_mul_of_pos_right h.dm jp
  have wi : cap k z * (cap k z)⁻¹ = 1 := mul_inv_cancel₀ zc.ne'
  obtain ⟨u,v⟩ := rootBound kp jp h.gap hp up hs h.E h.F (inv_pos.mpr zc) (h.isRoot _ wi)
  constructor
  · linarith only [mul_lt_mul_of_pos_left v zc,wi]
  · linarith only [mul_lt_mul_of_pos_left u zc,wi]

theorem Data.spin (h : Data x y n k b d j D z) :
    |n| * (b * cap k z) ≤ 1 := by
  have kp := h.kp
  have bp := h.bp
  rcases h.cap_nn.eq_or_lt with z0|zc
  · rw [← z0,mul_zero,mul_zero]; exact zero_le_one
  have hz : 0 ≤ 1-z^2 := by
    apply nonneg_of_mul_nonneg_right _ kp
    have e := h.limit.1
    unfold cap at e
    linarith
  have eq : (k^2-(n*b)^2)*mass k b d j D = k^2*(1+b*(1-z^2)) := by
    apply mul_left_cancel₀ zc.ne'
    have e := h.third
    rw [← h.law, mul_pow, h.first] at e
    linarith only [e]
  have hm : 0 < mass k b d j D := by linarith only [h.mass_gt]
  have hpos : 0 < (k^2-(n*b)^2)*mass k b d j D := by rw [eq]; positivity
  have a := pos_of_mul_pos_left hpos hm.le
  have c : |n| *b ≤ k := by
    by_contra! f
    have e := pow_lt_pow_left₀ f kp.le (by decide : 2 ≠ 0)
    rw [mul_pow, sq_abs, ← mul_pow] at e
    linarith
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right c zc.le) h.limit.2

theorem Data.strict (h : Data x y n k b d j D z) :
    (|x|+|y|)^2 < 1+b*cap k z := by
  obtain ⟨dn,_,du,dk⟩ := h.size
  have he : y^2*(1+b*cap k z) ≤ d*j := by
    rw [h.ysq,← h.prod]
    have bp := h.bp
    linarith only [mul_nonneg (mul_nonneg dn bp.le) (sub_nonneg.mpr h.limit.2)]
  have hy : y^2 ≤ j := by
    have bp := h.bp
    nlinarith only [he, mul_nonneg (sq_nonneg y) (mul_nonneg bp.le h.cap_nn),
      mul_nonneg h.jn (sub_nonneg.mpr du)]
  have hu : x^2 = 1-d-j+y^2+b*cap k z := h.xx
  have r : (2*|x| *|y|)^2 < (d+j-2*y^2)^2 := by
    rw [mul_pow,mul_pow,sq_abs,sq_abs]
    linear_combination 4*he + 4*y^2*hu + sq_pos_of_ne_zero (sub_ne_zero.mpr h.gap.ne')
  have v : 2*|x| *|y| < d+j-2*y^2 :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith only [hy,h.gap]) r
  rw [add_sq,sq_abs,sq_abs]
  linarith

theorem diamond (h : Data x y n k b d j D z) (hn : n ≠ 0) :
    (|x|+|y|)^2 < 1+1/|n| := by
  exact h.strict.trans_le (add_le_add_right ((le_div_iff₀' (abs_pos.mpr hn)).mpr h.spin) _)

#print axioms diamond
end Lens
