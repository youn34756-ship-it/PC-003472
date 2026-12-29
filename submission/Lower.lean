import Base
namespace Lens
set_option maxHeartbeats 1000000

theorem interpolate {k d j D w l U : ℝ} (hw : 0 < w) (hu : w ≤ 4*k)
    (h1 : l ≤ D) (h2 : D < U) (h3 : 0 ≤ H k d j l w)
    (h4 : 0 < H k d j U w) (h5 : D = l → 0 < H k d j l w) :
    0 < H k d j D w := by
  apply concave (f := fun a => H k d j a w) (a := w*(4*k-w)) _ _ h1 h2 h3 h4 h5
  · unfold H AD P; ring
  · exact mul_nonneg hw.le (sub_nonneg.mpr hu)

theorem zeroBound {k d j w s t : ℝ} (he : s*t = (1+(k-1)*w)*d*j)
    (hp : 0 ≤ s+t) (hm : s+t ≤ k+(1-w)*(1-d-j)) : 0 ≤ H k d j 0 w := by
  have h := pow_le_pow_left₀ hp hm 2
  unfold H AD P
  linear_combination h + sq_nonneg (s-t) - 4*he

theorem highBound {k d j D w U : ℝ} (hk : 1 ≤ k) (hj : 0 < j)
    (hd : j < d) (hd1 : d < 1) (hw : 0 < w) (ht : w ≤ k)
    (hD : 0 < D) (hU : D < U) (hf : 0 ≤ k-j-k*d+k*D)
    (up : 0 < H k d j U w) : 0 < H k d j D w := by
  have kp : 0 < k := by linarith
  have dp := hj.trans hd
  have k1 := sub_nonneg.mpr hk
  obtain ⟨r,hr⟩ : ∃ r, k*r=j := ⟨j/k, by field_simp⟩
  by_cases h : d+r ≤ 1
  · have rp : 0 ≤ r := nonneg_of_mul_nonneg_right (by rw [hr]; exact hj.le) kp
    refine interpolate hw (by linarith) hD.le hU ?_ up (fun e => (hD.ne' e).elim)
    apply zeroBound (s := k*d) (t := (1+(k-1)*w)*r)
    · linear_combination d*(1+(k-1)*w)*hr
    · positivity
    · have e := mul_nonneg (show 0 ≤ 1+k-w by linarith) (show 0 ≤ 1-d-r by linarith)
      linear_combination e - (1-w)*hr
  · have le : d+r-1 ≤ D := by
      apply le_of_mul_le_mul_left _ kp
      linarith
    have sq : H k d j (d+r-1) w = (-d*k+j*k*w+j*k-j*w-k^2+k)^2 / k^2 := by
      apply (eq_div_iff (by positivity : k^2 ≠ 0)).2
      rw [← hr]
      unfold H AD P
      ring
    have sn : -d*k+j*k*w+j*k-j*w-k^2+k < 0 := by
      have a := mul_nonneg (mul_nonneg hj.le k1) (sub_nonneg.mpr ht)
      have b := mul_nonneg k1 (sub_nonneg.mpr (hd.trans hd1).le)
      nlinarith only [a, mul_nonneg kp.le b, mul_pos kp (sub_pos.mpr hd)]
    have strict : 0 < H k d j (d+r-1) w := by
      rw [sq]
      exact div_pos (sq_pos_of_ne_zero sn.ne) (by positivity)
    exact interpolate hw (by linarith) le hU strict.le up (fun _ => strict)

theorem lowBound {k d j D w U : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hj : 0 < j) (hd : j < d) (hd1 : d < k) (hw : 0 < w)
    (ht : w ≤ 1) (hw4 : w ≤ 4*k) (hD : 0 < D) (hU : D < U)
    (he : 0 ≤ k-d-k*j+k*D) (up : 0 < H k d j U w) : 0 < H k d j D w := by
  have dp := hj.trans hd
  obtain ⟨r,hr⟩ : ∃ r, k*r=d := ⟨d/k, by field_simp⟩
  by_cases h : r+j ≤ 1
  · have hj2 : 2*j ≤ 1 := by
      have rp : 0 ≤ r := nonneg_of_mul_nonneg_right (by rw [hr]; exact dp.le) hk
      nlinarith only [h,hr,hd,mul_nonneg rp (sub_nonneg.mpr hk1)]
    have hs : 0 ≤ k-d-k*j := by nlinarith only [hr,mul_le_mul_of_nonneg_left h hk.le]
    have ha : 0 ≤ 1-d-2*j+k*j := by
      nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hj2)]
    refine interpolate hw hw4 hD.le hU ?_ up (fun e => (hD.ne' e).elim)
    apply zeroBound (s := d) (t := (1+(k-1)*w)*j)
    · ring
    · have : 0 ≤ 1+(k-1)*w := by nlinarith only [ht,mul_pos hk hw]
      positivity
    · linarith only [hs,mul_nonneg (sub_nonneg.mpr ht) ha]
  · have le : r+j-1 ≤ D := by
      apply le_of_mul_le_mul_left _ hk
      linarith
    have sq : H k d j (r+j-1) w = (d*k*w+d*k-d*w-j*k-k^2+k)^2 / k^2 := by
      apply (eq_div_iff (by positivity : k^2 ≠ 0)).2
      rw [← hr]
      unfold H AD P
      ring
    have sn : 0 < d*k*w+d*k-d*w-j*k-k^2+k := by
      nlinarith only [mul_nonneg (mul_nonneg dp.le (sub_nonneg.mpr hk1)) (sub_nonneg.mpr ht),
        mul_nonneg (sub_nonneg.mpr hd1.le) (sub_nonneg.mpr hk1), mul_pos hk (sub_pos.mpr hd)]
    have strict : 0 < H k d j (r+j-1) w := by rw [sq]; positivity
    exact interpolate hw hw4 le hU strict.le up (fun _ => strict)
end Lens
