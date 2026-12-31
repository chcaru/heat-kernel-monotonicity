/-
Differentiate the transformation rule for vector fields.
-/
import PolarHeat.RecenterPull
import PolarHeat.FieldInterior

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

set_option maxHeartbeats 440000 in
theorem derivative_field (hz : z ∈ (chartAt E p).target) (hy : FieldAt Y ((chartAt E p).symm z))
    (u : E) :
    let q := (chartAt E p).symm z
    let T := overlap E p q
    let A := fderiv ℝ T z
    A (fderiv ℝ (coord p Y) z u) + fderiv ℝ (fderiv ℝ T) z u (coord p Y z) =
      fderiv ℝ (coord q Y) (T z) (A u) := by
  let q := (chartAt E p).symm z
  let T := overlap E p q
  have hi : z ∈ T.source := recenter hz
  have he : (fun w => fderiv ℝ T w (coord p Y w)) =ᶠ[𝓝 z] coord q Y ∘ T := by
    filter_upwards [T.open_source.mem_nhds hi] with w hw using field_transition hw Y
  have hs : ContDiffAt ℝ ∞ T z := regular hi
  have hd := ((hs.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hf : DifferentiableAt ℝ (coord q Y) (T z) := diff hy
  have ha := (hd.clm_apply (diff_at hz hy).hasFDerivAt).fderiv
  rw [he.fderiv_eq,(hf.hasFDerivAt.comp z (hs.differentiableAt (by simp)).hasFDerivAt).fderiv] at ha
  exact DFunLike.congr_fun ha.symm u

end Levi
end
end PolarHeat.Riemann
