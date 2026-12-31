/-
Genuine smooth radial initial data, using the smooth squared distance near the diagonal.
-/
import PolarHeat.RadialCutoff

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

include s in
theorem Symmetric.small_data (x : X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r < δ →
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (radialAt x (profile r)) := by
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  have h : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ (fun y : X => (x,y)) :=
    (contMDiff_const (c := x)).prodMk (contMDiff_id (M := X))
  have hn := (h.continuous.tendsto x).eventually (action_near (E := E) x)
  obtain ⟨δ,hδ,hc⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨δ,hδ,fun r hr hrd y => ?_⟩
  by_cases he : dist y x < δ
  · exact (contMDiffAt_iff_contDiffAt.mpr (taper_smooth r).contDiffAt).comp y
      ((hc he).comp y (h y))
  have hp : r < dist x y := by rw [dist_comm]; exact hrd.trans_le (le_of_not_gt he)
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [((continuous_const.dist continuous_id).tendsto y).eventually
    (lt_mem_nhds hp)] with v hv using profile_zero hr (le_of_lt hv)
end
end PolarHeat.Riemann
