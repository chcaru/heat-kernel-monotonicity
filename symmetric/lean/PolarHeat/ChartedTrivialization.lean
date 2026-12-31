/-
Identify the coordinate representative with the tangent bundle trivialization.
-/
import PolarHeat.RecoverChartedField

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

theorem trivial (ht : q ∈ (chartAt E p).source) (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    coord p Y (chartAt E p q) =
      (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearMapAt ℝ q (Y q) := by
  let T := trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
  have ha : q ∈ T.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; exact ht
  have hb := T.symmL_continuousLinearMapAt (R:=ℝ) ha (Y q)
  have hc := TangentBundle.symmL_trivializationAt (I:=𝓘(ℝ,E)) ht
  rw [modelWithCornersSelf_coe,Set.range_id,mfderivWithin_univ] at hc
  have hd := recover ((chartAt E p).map_source ht) Y
  apply (invertible ((chartAt E p).map_source ht)).injective
  rw [hd]
  let t : X → E := fun x => Y x
  refine (congrArg t ((chartAt E p).left_inv ht)).trans ?_
  unfold T at hb
  rw [hc] at hb
  exact hb.symm

end Levi
end
end PolarHeat.Riemann
