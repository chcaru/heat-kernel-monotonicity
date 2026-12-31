/-
The second covariant tensor is precisely the Hessian used for the heat equation.
-/
import PolarHeat.ScalarInitial
import PolarHeat.ConnectionTensorRule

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

open FiberBundle

theorem IsLevi.tensor_two (hc : IsLevi C) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (u v : TangentSpace 𝓘(ℝ,E) p) :
    tensor f p (Fin.cons u (fun _ : Fin 1 => v)) = hessian C f p u v := by
  have h := hc.tensor_rule (V:=fun _ : Fin 1 => extend E v) hf
    (fun _ => mdifferentiableAt_extend 𝓘(ℝ,E) E v) u
  have he (y : X) (w : Fin 1 → TangentSpace 𝓘(ℝ,E) y) :=
    tensor_one ((hf y).mdifferentiableAt (by simp)) w
  simp only [he,extend_apply_self, Fintype.sum_unique, Fin.default_eq_zero, Function.update_self] at h
  exact h

end Levi
end
end PolarHeat.Riemann
