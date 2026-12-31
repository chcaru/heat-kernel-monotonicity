/-
An error smaller than first order, uniformly over all starting times of the heat evolution.
-/
import PolarHeat.HomogeneousTelescoping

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

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real Bridge
namespace HeatKernel
include k

variable (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y)
include h

theorem walk_step (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 ≤ s → ∀ p,
      |Walk.step μ t (action μ K f s) p - action μ K f (t+s) p| ≤ t*ε := by
  haveI := k.volume.1
  haveI := k.support
  obtain ⟨C,d⟩ := k.walk_error h
  have hC := d.positive
  have a := k.walk_semigroup
  obtain ⟨δ,hδ,hd⟩ := (k.uniform_measure h).slices a d hf (show 0 < ε/2/C by positivity)
  obtain ⟨B,hB,hb⟩ := Walk.bounded hf
  filter_upwards [d.one he hB hδ,self_mem_nhdsWithin] with t ht (hp : 0 < t) s hs p
  have hu := ht p (a.row hp p) _ (a.cont hs hf) (a.bound hs hf hb) (hd _ hs p)
  rw [← a.add hp hs hf] at hu
  exact hu

end HeatKernel

end
end PolarHeat.Riemann
