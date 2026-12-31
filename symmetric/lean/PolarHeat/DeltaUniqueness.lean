/-
Use the smooth row at a fixed time as a test. The propagating interval stays fixed as the initial time tends to zero.
-/
import PolarHeat.DeltaShift
import PolarHeat.CompactHeatSmooth

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {K F : ℝ → X → X → ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

variable {o : X}

namespace DeltaSolution
variable (d : DeltaSolution E μ o u)
include d

variable [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem identify (k : HeatKernel E ν K) (v : ProbabilityVolume E μ) (ht : 0 < t) (x : X) :
    u t x = K t o x := by
  have he := v.unique k.volume
  subst ν
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (K t x) :=
    (k.smooth_endpoints t ht).comp (contMDiff_const.prodMk contMDiff_id)
  have h := d.initial (K t x) hs
  have hl : Tendsto (fun s => u (s+t) x) (𝓝[>] 0) (𝓝 (u t x)) := by
    have a := (d.equation t ht x).continuousAt
    have b : Tendsto (fun s : ℝ => s + t) (𝓝[>] 0) (𝓝 t) := by
      have a : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using a.add_const t
    exact a.tendsto.comp b
  rw [k.balance t ht o x]
  exact tendsto_nhds_unique hl (h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s h using (d.propagate k h ht x).symm))

end DeltaSolution

end
end PolarHeat.Riemann
