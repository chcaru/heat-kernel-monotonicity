/-
Iterated covariant derivative as an actual multilinear map on the tangent space.
-/
import PolarHeat.ScalarTensor
import PolarHeat.TensorFrameIndependence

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

theorem tensor_linear (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (p : X) (n : ℕ) :
    ∃ T : MultilinearMap ℝ (fun _ : Fin n => TangentSpace 𝓘(ℝ,E) p) ℝ,
      ∀ v, T v = tensor f p v :=
  ⟨(slots n (scalar_reg hf p)).multilinear,fun _ => rfl⟩

attribute [local instance] tangentFinite

theorem tensor_norm (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (p : X) (n : ℕ)
    {ι : Type} [Fintype ι] (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) p)) :
    covariantNorm E f n p = Real.sqrt (∑ v : Fin n → ι, tensor f p (a ∘ v)^2) := by
  obtain ⟨T,hT⟩ := tensor_linear hf p n
  have h := basis_tensor T (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) p)) a
  simp only [hT] at h
  simp only [covariantNorm,frame,chart_differential]
  exact congrArg Real.sqrt h

end Levi
end
end PolarHeat.Riemann
