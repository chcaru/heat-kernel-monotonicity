/-
The explicit rotation parameters in radians at the cancelling foot and along the tangent line.
-/
import PolarHeat.FramedPointSource

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open ThreePlane ThreePlane.Flat ClassicalType Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean
theorem cancelling_line (v : ℝ) :
    angles (ClassicalType.point (axis 2) 1 2 + v • direction (axis 2) 1 2) =
      ordered (ThreePlane.axes 2 (fun i => π * if i = 0 then 2/3-v else 1/3+v)) := by
  unfold angles
  congr 2
  funext i
  simp only [coord,entry,ClassicalType.point,direction,inner_add_right,real_inner_smul_right,
    inner_neg_right,(ThreePlane.Flat.chart 2).dual]
  fin_cases i <;> norm_num [Fin.ext_iff]
  ring

theorem base_frame : angles (0 : ↥(plane 2)) = ordered (0 : Tangent 2) := by
  simp [angles,coord,entry,ThreePlane.axes]
  rfl

end
end PolarHeat.Riemann
