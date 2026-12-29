/-
Parseval's identity in the tangent frame and the coordinate trace formula on a flat torus.
-/
import PolarHeat.ChartDifferential
import PolarHeat.TorusGram
import PolarHeat.TorusLength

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

variable [FiniteDimensional ℝ E]
attribute [local instance] tangentFinite

set_option backward.isDefEq.respectTransparency false in
lemma parseval (h : Atlas L) (x : Flat L) (w : E) :
    letI := h.tensor
    ∑ j, ⟪w, frame E x j⟫ ^ 2 = ‖w‖ ^ 2 := by
  letI := h.tensor
  have he := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) x)).sum_sq_norm_inner_left
    (show TangentSpace 𝓘(ℝ,E) x from w)
  simp only [Real.norm_eq_abs,sq_abs] at he
  rw [← h.tangent_norm x w,← he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frame,chart_differential]
  rfl

lemma chart_laplace (h : Atlas L) (x : Flat L) (f : Flat L → ℝ) :
    letI := h.tensor
    laplacian E f x =
      ∑ i, second (f ∘ proj L) (chartAt E x x) (frame E x i) (frame E x i) := by
  letI := h.tensor
  have he : inChart E f x =ᶠ[𝓝 (chartAt E x x)] f ∘ proj L := by
    filter_upwards [(chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    exact congrArg f (h _ (chart_mem_atlas E x) hz)
  simp only [laplacian,h.chart_connection,zero_mul,Finset.sum_const_zero,sub_zero,second,
    he.fderiv.fderiv_eq]

end Atlas
end
end PolarHeat.Riemann.Torus
