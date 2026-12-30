/-
The intrinsic speed limit along arbitrary differentiable curves in the specified frames.
-/
import PolarHeat.SpeedTensor

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]
namespace SpeedAtlas
variable (h : SpeedAtlas E X)

omit [FiniteDimensional ℝ E]
set_option backward.isDefEq.respectTransparency false in
lemma frame_norm (x : X) (v : E) :
    letI := h.tensor
    ‖(show TangentSpace 𝓘(ℝ,E) x from v)‖ = ‖v‖ := by
  letI := h.tensor
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]

lemma speed_limit {c : ℝ → X} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t) :
    letI := h.tensor
    Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2) (𝓝[≠] 0)
      (𝓝 (‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1‖^2)) := by
  letI := h.tensor
  let e := chartAt E (c t)
  have ht : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (c t) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source E _))
  have hd := mdifferentiableAt_iff_differentiableAt.mp
    ((ht.mdifferentiableAt (by simp)).comp t hc)
  have ha := (hasDerivAt_id' (0:ℝ)).const_add t
  have hh := hd.hasDerivAt.scomp_of_eq 0 ha (by simp)
  rw [one_smul] at hh
  have he := h.at_center (x := c t)
    (show (fun u => c (t+u)) 0 = c t by simp)
    (ContinuousAt.comp (by simpa using hc.continuousAt) ha.continuousAt) hh
  rw [mfderiv,if_pos hc,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ,
    h.frame_norm]
  exact he
end SpeedAtlas
end
end PolarHeat.Riemann
