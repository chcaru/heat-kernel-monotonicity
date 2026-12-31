/-
Differentiable maps on the model space define differentiable tangent sections.
-/
import PolarHeat.TwiceField

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

set_option backward.isDefEq.respectTransparency false in
theorem model_diff {V : E → E} (h : DifferentiableAt ℝ V z) :
    FieldAt (X:=E) (E:=E) (fun w => V w) z := by
  have hm : @MDifferentiableAt ℝ _ E _ _ E _ 𝓘(ℝ,E) E _ _ _ _ _ _ _ (𝓘(ℝ,E).tangent) (ModelProd E E) _ (chartedSpaceSelf _) (fun w => ((w,V w) : ModelProd E E)) z := by
    rw [mdifferentiableAt_iff,modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ]
    exact ⟨continuousAt_id.prodMk_nhds h.continuousAt,differentiableAt_id.prodMk h⟩
  have hc := (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I:=𝓘(ℝ,E))
    (n:=∞)).mdifferentiable (by simp)
  have h' := @MDifferentiableAt.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chartedSpaceSelf (ModelProd E E))
    _ _ _ _ _ _ _ _ _ (fun w => ((w,V w) : ModelProd E E)) z _ (hc _) hm
  exact h'

end Levi
end
end PolarHeat.Riemann
