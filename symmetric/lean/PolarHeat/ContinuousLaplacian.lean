/-
Twice continuous differentiability suffices for a continuous intrinsic Laplacian.
-/
import PolarHeat.ChartLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 120000 in
omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem delta_continuous {g : E → Form E} {w : E → ℝ}
    (hg : ContDiffAt ℝ ∞ g z) (hp : Positive (g z)) (hf : ContDiffAt ℝ 2 w z) :
    ContinuousAt (delta g w) z := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g z) :=
    hp.invertible.contDiffAt_map_inverse
  have hv := (hi.comp z hg).continuousAt
  have hd := hf.fderiv_right (m := 1) (by norm_num)
  have hh := (hd.fderiv_right (m := 0) (by simp)).continuousAt
  have hj := (hg.fderiv_right (m := ∞) (by simp)).continuousAt
  have ha := hv.clm_apply hd.continuousAt
  unfold delta pair
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => ?_
  simp only [cov_apply,second]
  have hb := hv.clm_apply (continuousAt_const (y := innerSL ℝ (stdOrthonormalBasis ℝ E i)))
  have he : ContinuousAt (fun _ : E => stdOrthonormalBasis ℝ E i) z := continuousAt_const
  have h₁ := ((hj.clm_apply he).clm_apply hb).clm_apply ha
  have h₂ := ((hj.clm_apply ha).clm_apply he).clm_apply hb
  exact (((hh.clm_apply he).clm_apply hb).sub (h₁.sub ((continuousAt_const (y := (1:ℝ)/2)).mul h₂))).tendsto

theorem Twice.continuous_laplacian (hf : Twice E f) : Continuous (laplacian E f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let c := chartAt E x
  have hx := mem_chart_source E x
  have hz := c.open_target.mem_nhds (c.map_source hx)
  have h := delta_continuous ((chartForm_smooth x).contDiffAt hz)
    (positive_chart (c.map_source hx)) (hf x)
  apply (h.comp (c.continuousAt hx)).congr
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact (hf.chart_laplace (c.map_source hy)).symm.trans (congrArg _ (c.left_inv hy))
end
end PolarHeat.Riemann
