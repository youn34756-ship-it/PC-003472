import Entries
namespace Lens.Rod
set_option maxHeartbeats 1200000
variable {r : Rod}

theorem ranks (g : Admissible r) :
    r.d*r.J = r.L*r.y^2 ∧ r.j*(r.h*r.k+r.J) = (r.L+r.h)*r.y^2 := by
  have eq (s : ℝ) := r.minor s
  have e := eq 0
  have f := eq (-r.h)
  rw [(g.symmetry 0).2.1,n20,n00,n22] at e
  rw [(g.symmetry (-r.h)).2.1,n20,n00,n22] at f
  constructor
  · apply mul_left_cancel₀ g.lp.ne'
    linear_combination -e
  · apply mul_left_cancel₀ (add_pos g.lp g.hp).ne'
    unfold d at f
    linear_combination -f

theorem nonnegativeJ (g : Admissible r) : 0 ≤ r.j := by
  have s := g.leftEnd
  rw [n22] at s
  have p : 0 < r.h*r.k+r.J := by linarith only [s]
  apply nonneg_of_mul_nonneg_left _ p
  rw [(ranks g).2]
  exact mul_nonneg (add_pos g.lp g.hp).le (sq_nonneg _)

theorem rodsizes (g : Admissible r) : 0 < r.d ∧ 0 < r.m ∧ r.j < r.d ∧ r.d < r.m := by
  have a := nonnegativeJ g
  have b := g.hp
  have c := g.lp
  unfold m d
  constructor
  · positivity
  exact ⟨by positivity,by linarith,by linarith⟩

theorem keyRank (g : Admissible r) : r.k*(r.d*r.j) = r.m*r.y^2 := by
  obtain ⟨a,b⟩ := ranks g
  apply mul_left_cancel₀ g.hp.ne'
  unfold m d at *
  linear_combination (r.h+r.j)*b - r.j*a

theorem kpos (g : Admissible r) : 0 < r.k := by
  obtain ⟨dp,mp,_,_⟩ := rodsizes g
  rcases eq_or_ne r.y 0 with e|e
  · have q := (ranks g).1
    rw [e] at q
    have j0 := (mul_eq_zero.mp (show r.d*r.J = 0 by linarith only [q])).resolve_left dp.ne'
    have s := g.leftEnd
    rw [n22,j0] at s
    apply pos_of_mul_pos_right _ g.hp.le
    linarith only [s]
  exact pos_of_mul_pos_left ((keyRank g).symm ▸ mul_pos mp (sq_pos_of_ne_zero e) :
    0 < r.k*(r.d*r.j)) (mul_nonneg dp.le (nonnegativeJ g))

noncomputable def D (r : Rod) := r.d*r.j/r.m

theorem calcD (g : Admissible r) :
    r.m*r.D=r.d*r.j ∧ r.y^2=r.k*r.D ∧ r.J = r.j-r.k*r.D + (r.k-1)*r.j := by
  obtain ⟨dp,mp,_,_⟩ := rodsizes g
  have a : r.m*r.D=r.d*r.j := by unfold D; field_simp
  have b : r.y^2 = r.k*r.D := by
    apply mul_left_cancel₀ mp.ne'
    rw [← keyRank g,mul_left_comm r.m r.k,a]
  refine ⟨a,b,?_⟩
  apply mul_left_cancel₀ dp.ne'
  have p := (ranks g).1
  rw [b] at p
  unfold m at a
  linear_combination p + r.k*a

theorem ends (g : Admissible r) :
    0 ≤ r.k-r.d-r.k*r.j+r.k*r.D ∧ 0 ≤ r.k-r.j-r.k*r.d+r.k*r.D := by
  have a := g.innerEnd
  have b := g.horizonEnd
  unfold q at a b
  rw [(calcD g).2.2] at a b
  unfold d at b ⊢
  unfold d at a
  constructor <;> linarith only [a,b]

theorem outer (g : Admissible r) :
    r.m*(r.N r.L).i = -r.b*r.L*(r.L+r.h) ∧
    r.m*r.q r.L = r.b*(r.L*(r.L+r.h)+r.L+r.d) := by
  rw [n22,q,(calcD g).2.2]
  have a := (calcD g).1
  unfold b m d at *
  constructor
  · linear_combination r.k*a
  · linear_combination -r.k*a

theorem bpos (g : Admissible r) : 0 < r.b := by
  obtain ⟨dp,mp,_,_⟩ := rodsizes g
  have hp := g.hp
  have lp := g.lp
  have e := mul_pos mp g.rightEnd
  rw [(outer g).2] at e
  exact pos_of_mul_pos_left e (by positivity)

noncomputable def z (r : Rod) := r.W/r.b
theorem wz (g : Admissible r) : r.W = r.b*r.z ∧ r.V = r.k*r.z := by
  have bp := bpos g
  have w : r.W = r.b*r.z := by unfold z; field_simp
  have e := congrArg (fun a => r.m*a) r.endColumn
  change r.m*(r.N r.L).h = r.m*((r.V+r.W)*(r.N r.L).i) at e
  rw [(g.symmetry r.L).2.2,n12,mul_left_comm r.m (r.V+r.W),(outer g).1] at e
  have a : r.m*r.W = r.b*(r.V+r.W) := by
    apply mul_right_cancel₀ (mul_pos g.lp (add_pos g.lp g.hp)).ne'
    linear_combination -e
  constructor
  · exact w
  apply mul_left_cancel₀ bp.ne'
  rw [mul_left_comm r.b r.k,← w]
  unfold b at a ⊢
  linarith only [a]
end Lens.Rod
