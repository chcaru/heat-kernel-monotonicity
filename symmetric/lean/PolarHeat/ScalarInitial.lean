/-
Order zero is evaluation and order one is the ordinary differential.
-/
import PolarHeat.ScalarMultilinear
import PolarHeat.ChartedScalarDerivative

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

variable {f : X → ℝ} {n : ℕ}

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem tensor_zero (f : X → ℝ) (p : X) (v : Fin 0 → TangentSpace 𝓘(ℝ,E) p) :
    tensor f p v = f p :=
  congrArg f ((chartAt E p).left_inv (mem_chart_source E p))

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem tensor_one (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,E) p) :
    tensor f p v = mvfderiv 𝓘(ℝ,E) f p (v 0) := by
  obtain ⟨ha,hb⟩ := scalar hf
  let q : Args E 1 := (chartAt E p p,fun i => v i)
  change fderiv ℝ (inChart E f p ∘ Prod.fst) (tail q) (horizontal (chartForm p) q) = _
  have hc := ha.hasFDerivAt.comp (f:=Prod.fst) (tail q) (hasFDerivAt_fst)
  rw [hc.fderiv,mvfderiv,hb]
  rfl

end Levi
end
end PolarHeat.Riemann
