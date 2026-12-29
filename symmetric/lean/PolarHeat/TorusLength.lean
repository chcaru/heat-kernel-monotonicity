/-
Projection to the torus preserves the length of every continuously differentiable curve.
-/
import PolarHeat.TorusTensor
import PolarHeat.TorusProjection

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
lemma tangent_norm (h : Atlas L) (x : Flat L) (w : E) :
    letI := h.tensor
    ‖(show TangentSpace 𝓘(ℝ,E) x from w)‖ = ‖w‖ := by
  letI := h.tensor
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]

lemma project_length (h : Atlas L) (γ : ℝ → E) (hg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ) :
    letI := h.tensor
    pathELength 𝓘(ℝ,E) (proj L ∘ γ) 0 1 = pathELength 𝓘(ℝ,E) γ 0 1 := by
  letI := h.tensor
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  congr 1
  funext t
  rw [mfderiv_comp t (h.proj_smooth _ |>.mdifferentiableAt (by simp))
    (hg t |>.mdifferentiableAt one_ne_zero),h.proj_deriv]
  rw [← ofReal_norm,← ofReal_norm,norm_tangentSpace_vectorSpace]
  exact congrArg ENNReal.ofReal (h.tangent_norm (proj L (γ t)) _)

end Atlas
end
end PolarHeat.Riemann.Torus
