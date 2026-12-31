/-
A point source anywhere on the manifold determines every heat value on an open compact component, including the identically zero case.
-/
import PolarHeat.RestrictFlow

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

open scoped ENNReal

variable [CompactSpace Y] {o : X} {u : ℝ → X → ℝ} {K : ℝ → Y → Y → ℝ}
    (d : DeltaSolution E μ o u) (k : HeatKernel E (portion μ p) K) {s t : ℝ}

include d k

theorem propagation (hs : 0 < s) (ht : 0 < t) (y : Y) :
    u (s+t) (p y) = (mass μ p)⁻¹ * ∫ x, u s x * Function.extend p (K t y) 0 x ∂μ := by
  rw [← h.integral_pair]
  have hc : Continuous (fun y => u s (p y)) :=
    d.continuous.comp_continuous (continuous_const.prodMk h.embedding.continuous)
      (fun _ => ⟨hs,Set.mem_univ _⟩)
  have he := (h.restrict (d.shift hs)).unique (k.solves _ hc) (by simp [action]) ht.le
  exact (congrFun he y).trans (by simp [action,ht.ne',mul_comm])

theorem identify [IsRiemannianManifold 𝓘(ℝ,E) Y] (ht : 0 < t) (y : Y) :
    u t (p y) = (mass μ p)⁻¹ * Function.extend p (K t y) 0 o := by
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (K t y) :=
    (k.smooth_endpoints t ht).comp (contMDiff_const.prodMk contMDiff_id)
  have hl : Tendsto (fun s => u (s+t) (p y)) (𝓝[>] 0) (𝓝 (u t (p y))) := by
    apply (d.equation t ht (p y)).continuousAt.tendsto.comp (f := fun s => s+t)
    have a : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using a.add_const t
  apply tendsto_nhds_unique hl
  apply ((d.initial _ (h.smoothly hs)).const_mul (mass μ p)⁻¹).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs' using (h.propagation d k hs' ht y).symm

end Part

end Components
end
end PolarHeat.Riemann
