/-
Polynomial control of the Hilbert norm of every ordered covariant derivative near any evaluation point.
-/
import PolarHeat.UnitGrowth
import PolarHeat.FrameTransfer
import PolarHeat.CompactChartDecay
import PolarHeat.FiniteNormDecay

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

theorem growth_near (p : X) (n : ℕ) :
    ∃ S ∈ 𝓝 p, ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ x ∈ S, ∀ y,
      covariantNorm E (K t y) n x ≤ C / t^m := by
  obtain ⟨U,hU,ho,hs,hg⟩ := k.chart_growth p
  obtain ⟨P,hc,hP,hS⟩ := exists_compact_subset ho (mem_of_mem_nhds hU)
  obtain ⟨m,C,hC,hh⟩ := unit_growth hg ho ((chartForm_smooth p).mono hs)
    (fun _ hz => positive_chart (hs hz)) n hc hS
  let B := sqrt (Fintype.card (Fin n → Fin (Module.finrank ℝ E)))
  have hb : 0 ≤ B := sqrt_nonneg _
  refine ⟨(chartAt E p).source ∩ (chartAt E p) ⁻¹' P,inter_mem
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
    ((chartAt E p).continuousAt (mem_chart_source E p) (mem_interior_iff_mem_nhds.mp hP)),
    m,(B+1)*C,by positivity,?_⟩
  intro t ht x hx y
  rw [covariantNorm,mul_div_assoc]
  have hv := div_nonneg hC.le (pow_pos ht.1 m).le
  refine (finite_norm (A:=C/t^m) ?_ hv).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hv)
  intro i
  obtain ⟨v,hv,eq⟩ := frame_transfer (f := K t y) ho hx.1 (hS hx.2)
    (hg.smooth t ht.1 y) i
  rw [eq]
  exact hh t ht y _ hx.2 v hv

end HeatKernel
end
end PolarHeat.Riemann
