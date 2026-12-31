/-
The inverse chart differential recovers the original vector field from its expression, throughout the chart.
-/
import PolarHeat.ChartedVectorField

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

theorem invertible (hz : z ∈ (chartAt E p).target) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm z).IsInvertible := by
  have ht : z ∈ (extChartAt 𝓘(ℝ,E) p).target := by
    simpa using hz
  have h := isInvertible_mfderivWithin_extChartAt_symm ht
  rw [modelWithCornersSelf_coe,Set.range_id,mfderivWithin_univ] at h
  exact h

theorem recover (hz : z ∈ (chartAt E p).target) (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm z (coord (E:=E) p Y z) =
      Y ((chartAt E p).symm z) :=
  DFunLike.congr_fun (invertible hz).self_comp_inverse (Y ((chartAt E p).symm z))

end Levi
end
end PolarHeat.Riemann
