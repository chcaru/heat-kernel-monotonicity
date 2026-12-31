/-
Bundle chart of the continuous linear map of covariant differentiation.
-/
import PolarHeat.ChartedTrivialization
import PolarHeat.LocalConnectionFormula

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

def components (p : X) (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (z : E) :=
  fderiv ℝ (coord p Y) z + (coefficients (chartForm p) z).flip (coord p Y z)

set_option maxHeartbeats 630000 in
theorem IsLevi.components (hc : IsLevi C) (ht : q ∈ (chartAt E p).source) (hy : FieldAt Y q) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) E (TangentSpace 𝓘(ℝ,E))
      p q p q (C Y q) = Levi.components p Y (chartAt E p q) := by
  ext v
  let T := trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
  let V := fun t => T.symmL ℝ t v
  have ha : q ∈ T.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; exact ht
  have hb : coord p V (chartAt E p q) = v := by
    rw [trivial ht]
    exact T.continuousLinearMapAt_symmL (R:=ℝ) ha v
  have h : FieldAt Y ((chartAt E p).symm (chartAt E p q)) := by
    rw [(chartAt E p).left_inv ht]
    exact hy
  have hd := hc.coord_cov ((chartAt E p).map_source ht) h V
  rw [hb,trivial ht] at hd
  exact hd

end Levi
end
end PolarHeat.Riemann
