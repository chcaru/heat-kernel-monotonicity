/-
Second derivative of the polar metric in each radial direction, retaining every root projection.
-/
import PolarHeat.JacobiFactorJet
import PolarHeat.JacobiFrame

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → PDE.Factor V} (J : JacobiFrame Q)

theorem form_jet (v : V) (z : J.E) :
    Jet (fun t => J.form (t • v) z)
      (-(2/3) * ∑ i, (π * ⟪(Q i).a,v⟫)^2 * ‖(J.root i).starProjection z‖^2) := by
  have h (i : ι) : Jet (fun t => sinc (π * ⟪(Q i).a,t • v⟫)^2 *
      ‖(J.root i).starProjection z‖^2)
      (-(2/3)*((π * ⟪(Q i).a,v⟫)^2 * ‖(J.root i).starProjection z‖^2)) := by
    simp only [real_inner_smul_right,mul_left_comm π,← mul_assoc (-(2/3:ℝ))]
    exact factor _ _
  rw [Finset.mul_sum]
  simpa only [zero_add] using! (Jet.const (‖J.axis.toLinearMap.range.starProjection z‖^2)).add
    (Jet.sum univ h)

end NormalCurvature
end
end PolarHeat
