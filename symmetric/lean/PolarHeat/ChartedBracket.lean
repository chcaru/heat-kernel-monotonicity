/-
In centered coordinates the manifold Lie bracket is the antisymmetrization of the two field derivatives.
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

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem bracket (Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x) (p : X) :
    mlieBracket 𝓘(ℝ,E) Y Z p =
      fderiv ℝ (coord p Z) (chartAt E p p) (Y p) -
      fderiv ℝ (coord p Y) (chartAt E p p) (Z p) := by
  rw [mlieBracket,mlieBracketWithin_apply]
  simp only [modelWithCornersSelf_coe,Set.range_id,Set.preimage_univ,Set.inter_univ,
    mpullbackWithin_univ,lieBracketWithin_univ]
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p).inverse
    (lieBracket (E:=E) ℝ (coord p Y) (coord p Z) (chartAt E p p)) = _
  rw [chart_differential]
  change (ContinuousLinearMap.id ℝ E).inverse _ = _
  rw [ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,lieBracket,at_center,at_center]

end Levi
end
end PolarHeat.Riemann
