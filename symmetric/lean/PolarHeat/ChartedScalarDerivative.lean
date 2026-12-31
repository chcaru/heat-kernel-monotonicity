/-
Derivative and product rules at the point of the preferred chart, without additional local regularity assumptions.
-/
import PolarHeat.ChartedFieldDifferentiable

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem scalar {f : X → ℝ} (h : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p) :
    DifferentiableAt ℝ (inChart E f p) (chartAt E p p) ∧
    fderiv ℝ (inChart E f p) (chartAt E p p) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p := by
  refine ⟨?_,?_⟩
  · rw [mdifferentiableAt_iff,modelWithCornersSelf_coe,Set.range_id,
      differentiableWithinAt_univ] at h
    exact h.2
  rw [mfderiv,if_pos h,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem field_smul (f : X → ℝ) :
    coord p (f • Y) = fun z => inChart E f p z • coord p Y z := by
  unfold coord
  rw [mpullback_smul]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem field_add :
    coord p (Y+Z) = fun z => coord p Y z + coord p Z z := by
  unfold coord
  rw [mpullback_add]
  rfl

end Levi
end
end PolarHeat.Riemann
