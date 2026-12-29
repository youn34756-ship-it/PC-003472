import Upper
import Lower
namespace Lens
set_option maxHeartbeats 1300000

theorem tiny {k a v D : ℝ} (hk : 0 < k) (hk4 : 4*k ≤ 1)
    (hv : 0 < v) (ha : v < a) (hu : a < 1)
    (hD : 0 < D) (hU : D < k*a*v) :
    0 < H k (k*a) (k*v) D 1 ∧ 0 ≤ M k (k*a) (k*v) D 1 := by
  obtain ⟨hm,hn⟩ := lowUpper hk (by linarith) hv.le ha hu (le_refl 1)
  have a0 := hv.trans ha
  have v1 := ha.trans hu
  have av : a*v < 1 := by nlinarith only [mul_lt_mul_of_pos_right hu hv,v1]
  have l1 : 0 ≤ 1-4*k := by linarith
  have l2 : 0 ≤ 1-2*k := by linarith
  have e : 0 ≤ 1-2*k*(a+v)-(1-4*k)*a*v := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr v1.le),
      mul_nonneg l2 (mul_nonneg a0.le (sub_nonneg.mpr v1.le)),
      mul_nonneg l2 (mul_nonneg hv.le (sub_nonneg.mpr hu.le))]
  have z := sub_pos.mpr hU
  have e1 : H k (k*a) (k*v) D 1 = H k (k*a) (k*v) (k*a*v) 1 +
      (1-4*k)*(k*a*v-D)^2 + 2*k*(k*a*v-D)*(1-2*k*(a+v)-(1-4*k)*a*v) := by
    unfold H AD P; ring
  have e0 : 0 ≤ M k (k*a) (k*v) 0 1 := by
    have h : 0 ≤ 1-k*(a+v)-2*(1-k)*k*(a*v) := by
      nlinarith only [hk4,mul_nonneg hk.le (sub_nonneg.mpr hu.le),
        mul_nonneg hk.le (sub_nonneg.mpr v1.le), mul_nonneg hk.le (sub_nonneg.mpr av.le),
        mul_nonneg (sq_nonneg k) (mul_nonneg a0.le hv.le)]
    unfold M AD P
    linear_combination mul_nonneg hk.le h
  constructor
  · rw [e1]; positivity
  · have e2 : k*a*v*M k (k*a) (k*v) D 1 =
        (k*a*v-D)*M k (k*a) (k*v) 0 1 + D*M k (k*a) (k*v) (k*a*v) 1 +
        (1-2*k)*(k*a*v)*D*(k*a*v-D) := by unfold M AD P; ring
    apply nonneg_of_mul_nonneg_right _ (show 0 < k*a*v by positivity)
    rw [e2]; positivity

theorem rootBound {k d j D w : ℝ} (hk : 0 < k) (hj : 0 < j) (hd : j < d)
    (hD : 0 < D) (hU : k*D < d*j) (hsize : D < j)
    (he : 0 ≤ k-d-k*j+k*D) (hf : 0 ≤ k-j-k*d+k*D)
    (hw : 0 < w) (eq : H k d j D w = 0) : k < w ∧ 1 < w := by
  have df : d < k ∧ d < 1 := by
    have f : 0 < (k-j)*(1-d) := by linarith
    have l : d < k := by nlinarith only [he,mul_lt_mul_of_pos_left hsize hk]
    exact ⟨l,sub_pos.mp (pos_of_mul_pos_right f (sub_nonneg.mpr (hd.trans l).le))⟩
  rcases le_total 1 k with h|h
  · have h' : k < w := by
      apply lt_of_not_ge
      intro hwk
      have e : k*(d*j/k) = d*j := by field_simp
      have u := highUpper h hj.le hd df.2 e hwk
      exact (highBound h hj hd df.2 hw hwk hD ((lt_div_iff₀' hk).mpr hU) hf u).ne eq.symm
    exact ⟨h',h.trans_lt h'⟩
  · have h' : 1 < w := by
      apply lt_of_not_ge
      intro hw1
      obtain ⟨a,rfl⟩ : ∃ a, d=k*a := ⟨d/k, by field_simp⟩
      obtain ⟨v,rfl⟩ : ∃ v, j=k*v := ⟨j/k, by field_simp⟩
      have hv : 0 < v := pos_of_mul_pos_right hj hk.le
      have ha := lt_of_mul_lt_mul_left hd hk.le
      have hu : a < 1 := lt_of_mul_lt_mul_left (by simpa using df.1 : k*a < k*1) hk.le
      have hU' : D < k*a*v := by
        apply lt_of_mul_lt_mul_left _ hk.le
        linarith
      rcases le_total w (4*k) with h4|h4
      · have u := lowUpper hk h hv.le ha hu hw1
        exact (lowBound hk h hj hd df.1 hw hw1 h4 hD hU' he u.1).ne eq.symm
      · obtain ⟨a',b'⟩ := tiny hk (h4.trans hw1) hv ha hu hD hU'
        exact (lowerW a' b' hw1).ne eq.symm
    exact ⟨h.trans_lt h',h'⟩
end Lens
