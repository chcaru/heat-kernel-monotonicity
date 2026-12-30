/-
Uniform estimate in the Hilbert tensor norm near an arbitrary point.
-/
import PolarHeat.FrameTransfer
import PolarHeat.UnitDecay
import PolarHeat.FiniteNormDecay
import PolarHeat.CompactChartDecay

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
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace HeatKernel
open Real Stencil
include k

open Geometry.Tensor

set_option maxHeartbeats 800000 in
theorem tensor_near (p : X) (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ S ∈ 𝓝 p, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S, ∀ y,
      covariantNorm E (K t y) n x ≤ exp ((δ-dist y x^2)/(4*t)) := by
  obtain ⟨U,hU,ho,hs,hg,hk⟩ := k.chart_decay p
  obtain ⟨P,hc,hP,hS⟩ := exists_compact_subset ho (mem_of_mem_nhds hU)
  let H := fun (t : ℝ) y => K t y ∘ (chartAt E p).symm
  let D := fun (y : X) z => dist y ((chartAt E p).symm z)^2
  have h : Fast U D H := ⟨hg.smooth,hk⟩
  have he := unit_decay h ho ((chartForm_smooth p).mono hs)
    (fun _ hz => positive_chart (hs hz)) n hc hS (half_pos hd)
  refine ⟨(chartAt E p).source ∩ (chartAt E p) ⁻¹' P,inter_mem
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
    ((chartAt E p).continuousAt (mem_chart_source E p) (mem_interior_iff_mem_nhds.mp hP)),?_⟩
  filter_upwards [self_mem_nhdsWithin,he,
    fixed hd (sqrt (Fintype.card (Fin n → Fin (Module.finrank ℝ E))))]
    with t ht hh hb x hx y
  rw [covariantNorm]
  refine (finite_norm (A := exp ((δ/2-dist y x^2)/(4*t))) ?_ (exp_pos _).le).trans (hb _)
  intro i
  obtain ⟨v,hv,eq⟩ := frame_transfer (f := K t y) ho hx.1 (hS hx.2)
    (h.smooth t ht y) i
  rw [eq]
  have hu := hh y _ hx.2 v hv
  unfold D at hu
  rwa [(chartAt E p).left_inv hx.1] at hu

end HeatKernel
end
end PolarHeat.Riemann
