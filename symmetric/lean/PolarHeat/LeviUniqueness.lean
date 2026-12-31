/-
All Levi-Civita connections agree on differentiable fields. Their Hessian traces give the same Laplacian.
-/
import PolarHeat.IntrinsicKoszul
import PolarHeat.LeviTrace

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

variable {C : Connection E X}

open FiberBundle

theorem IsLevi.unique (hc : IsLevi C) (hy : FieldAt Y p) (u : TangentSpace 𝓘(ℝ,E) p) :
    C Y p u = cov E X Y p u := by
  apply ext_inner_right ℝ
  intro z
  have hu := mdifferentiableAt_extend 𝓘(ℝ,E) E u
  have hz := mdifferentiableAt_extend 𝓘(ℝ,E) E z
  have hh := (hc.koszul hu hy hz).trans (exists_levi.koszul hu hy hz).symm
  rw [extend_apply_self,extend_apply_self] at hh
  exact mul_left_cancel₀ two_ne_zero hh

theorem IsLevi.hessian_eq (hc : IsLevi C) (f : X → ℝ) (u v : TangentSpace 𝓘(ℝ,E) p) :
    hessian C f p u v = hessian (cov E X) f p u v := by
  unfold hessian fieldHess
  rw [hc.unique (mdifferentiableAt_extend 𝓘(ℝ,E) E v)]

theorem IsLevi.trace_eq (hc : IsLevi C) {ι : Type} [Fintype ι] {f : X → ℝ}
    (hf : Twice E f) (p : X) (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) p)) :
    laplacian E f p = ∑ i, hessian C f p (a i) (a i) := by
  simp only [hc.hessian_eq]
  exact trace hf p a

end Levi
end
end PolarHeat.Riemann
