/-
Smooth immersion and tangent norm under the induced tensor, in the given manifold atlas.
-/
import PolarHeat.EmbeddedSpeeds

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

variable {b : X → H} (h : Normalized E b)
variable [IsManifold 𝓘(ℝ,E) ∞ X]

include h in
omit [FiniteDimensional ℝ E] in
lemma smooth_image : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ b := by
  intro x
  have hx := (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt hx
  apply ((contMDiff_iff_contDiff.mpr (h.smooth x) _).comp x hg).congr_of_eventuallyEq
  filter_upwards [hx,hg.continuousAt.eventually (h.chart x)] with y hy he
  rw [Function.comp_apply,(chartAt E x).left_inv hy] at he
  exact he

omit [FiniteDimensional ℝ E] in
lemma differential (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    (show H from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x v) =
      fderiv ℝ (h.c x) (chartAt E x x) v := by
  rw [mfderiv,if_pos ((smooth_image h x).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ,← (h.chart x).fderiv_eq]
  rfl

lemma norm_image (x : X) :
    letI := (speeds h).tensor
    ∀ v : TangentSpace 𝓘(ℝ,E) x, ‖(show H from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x v)‖ = ‖v‖ := by
  letI := (speeds h).tensor
  intro v
  rw [differential h, (speeds h).frame_norm]
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,h.center]

end ChordAtlas
end
end PolarHeat.Riemann
