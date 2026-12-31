/-
Differentiate the directional derivative by a varying tangent field, keeping its first derivative term.
-/
import PolarHeat.ChartedFieldAction
import PolarHeat.ChartedScalarDerivative
import PolarHeat.SmoothScalar

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable {f : X → ℝ}

omit [FiniteDimensional ℝ E] in
theorem of_chart (h : DifferentiableAt ℝ (inChart E f p) (chartAt E p p)) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p := by
  have hx := mem_chart_source E p
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (chartAt E p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)
  apply ((mdifferentiableAt_iff_differentiableAt.mpr h).comp p
    (hc.mdifferentiableAt (by decide))).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
  simp only [inChart,Function.comp_apply,(chartAt E p).left_inv hy]

theorem second_action (hf : Twice E f) (hy : FieldAt Y p)
    (u : TangentSpace 𝓘(ℝ,E) p) :
    mvfderiv 𝓘(ℝ,E) (fun t => mvfderiv 𝓘(ℝ,E) f t (Y t)) p u =
      fderiv ℝ (inChart E f p) (chartAt E p p) (fderiv ℝ (coord p Y) (chartAt E p p) u) +
        second (inChart E f p) (chartAt E p p) u (Y p) := by
  have hd := ((hf p).fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have he : inChart E (fun t => mvfderiv 𝓘(ℝ,E) f t (Y t)) p =ᶠ[𝓝 (chartAt E p p)]
      fun z => fderiv ℝ (inChart E f p) z (coord p Y z) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds
      ((chartAt E p).map_source (mem_chart_source E p))] with z hz
    exact field_action hz ((hf.smooth _).mdifferentiableAt (by decide)) Y
  have ht := (hd.hasFDerivAt.clm_apply (diff hy).hasFDerivAt).congr_of_eventuallyEq he
  have ha := (scalar (of_chart ht.differentiableAt)).2
  rw [ht.fderiv,at_center] at ha
  exact DFunLike.congr_fun ha.symm u

end Levi
end
end PolarHeat.Riemann
