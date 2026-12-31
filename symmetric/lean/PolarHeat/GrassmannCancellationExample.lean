/-
The cancelled expansion on the oriented Grassmannian of three-planes in eight dimensions.
-/
import PolarHeat.GrassmannHeatExistence
import PolarHeat.GeometricCancellation

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open Riemann MeasureTheory
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {Y Z : Type} [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)]

open Stratum

theorem cancellation_example : ∃ G, Occurs 2 G ∧
    let f := axis 2
    let Q := factors 2
    let r := size
    let x := ClassicalType.point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/r + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / r ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / r)) := by
  obtain ⟨G,h⟩ := occurs (s:=2) (by decide)
  refine ⟨G,h,?_⟩
  obtain ⟨Y,_,_,_,q,_,_,μ,K,m,c,_,_,_,k,_,_,rfl⟩ := h
  have hh : ClassicalType.Family size 2 0 1 (axis 2) (factors 2) := by
    simpa using family (s:=2) (by decide)
  exact q.cancellation m k c (chart 2) hh.rows

end Flat

end
end PolarHeat.ThreePlane
