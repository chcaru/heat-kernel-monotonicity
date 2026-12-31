/-
The Levi-Civita derivative in any overlapping chart, including noncentral points.
-/
import PolarHeat.FieldChainRule
import PolarHeat.LeviUniqueness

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

variable {C : Connection E X} {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}

set_option maxHeartbeats 520000 in
theorem IsLevi.coord_cov (hc : IsLevi C) (hz : z ∈ (chartAt E p).target)
    (hy : FieldAt Y ((chartAt E p).symm z)) (U : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    coord p (fun t => C Y t (U t)) z =
      fderiv ℝ (coord p Y) z (coord p U z) + symbols (chartForm p) z (coord p U z) (coord p Y z) := by
  let q := (chartAt E p).symm z
  let T := overlap E p q
  have hi : z ∈ T.source := recenter hz
  have he (V : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
      fderiv ℝ T z (coord p V z) = (V q : E) :=
    (field_transition hi V).trans (at_center q V)
  apply (bijective hi).1
  have hd := derivative_field hz hy (coord p U z)
  change fderiv ℝ T z _ + _ = fderiv ℝ (coord q Y) (T z) (fderiv ℝ T z _) at hd
  rw [he U] at hd
  rw [he,map_add,Tensor.change (positive_chart hz) (pull hz),he U,he Y,
      hc.unique hy,cov_apply]
  rw [add_comm (symbols _ _ _ _),← add_assoc,hd]
  rfl

end Levi
end
end PolarHeat.Riemann
