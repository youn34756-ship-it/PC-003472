import Endpoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Lens

noncomputable def spin (M J : ℝ) : ℝ :=
  J / (M * Real.sqrt M) * Real.sqrt (27 * Real.pi / 32)

/-- Necessary finite rod data of a positive-mass four-rod lens.
The geometric input is the axis/horizon theorem and the endpoint conditions
specified in the proof. No converse to the rod reduction is assumed. -/
structure FourRod (M J₁ J₂ : ℝ) (n : ℤ) : Prop where
  positiveMass : 0 < M
  rods : ∃ r : Rod, r.System ∧ r.n = (n : ℝ) ∧
    r.x = spin M J₁ ∧ r.y = spin M J₂

theorem pc3472 {M J₁ J₂ : ℝ} {n : ℤ} (g : FourRod M J₁ J₂ n) :
    |spin M J₁| + |spin M J₂| < Real.sqrt (1 + 1 / |(n : ℝ)|) := by
  obtain ⟨r,sys,en,ex,ey⟩ := g.rods
  rw [← en, ← ex, ← ey]
  exact Real.lt_sqrt_of_sq_lt (Rod.spinBound (Rod.toAdmissible sys))

#print axioms pc3472
end Lens
