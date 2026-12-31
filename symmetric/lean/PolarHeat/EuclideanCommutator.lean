/-
Commutator formula with variable extensions of all three vectors.
-/
import PolarHeat.CoordinateNabla
import PolarHeat.NormalCurvature

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {U V W : E → E}

set_option maxHeartbeats 900000 in
theorem commutator (r : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ Positive (g y))
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x) (hw : ContDiffAt ℝ 2 W x) :
    nabla g U (nabla g V W) x - nabla g V (nabla g U W) x -
      nabla g (fun y => fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) W x =
      curvature g x (U x) (V x) (W x) := by
  rw [nabla,nabla,nabla,
      (nabla_derivative r hv hw).2,(nabla_derivative r hu hw).2]
  rw [nabla,nabla,curvature,(hw.isSymmSndFDerivAt (by simp)) (U x) (V x)]
  simp only [map_sub,map_add,_root_.sub_apply,coefficients_apply]
  abel

end Geometry.Tensor
end
end PolarHeat
