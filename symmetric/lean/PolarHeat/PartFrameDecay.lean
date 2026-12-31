/-
The derivative estimate on one open component is uniform both in the pole and in the point of evaluation.
-/
import PolarHeat.CompactFrameEstimate
import PolarHeat.ComponentKernelLaw
import PolarHeat.ComponentDistance
import PolarHeat.HeatTensorBound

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

variable [CompactSpace X] [CompactSpace Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (d : FundamentalSolution E μ K) (k : HeatKernel E (portion μ p) L)
include d k

open Function Set

theorem frame_decay (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ range p, frameEstimate E K n δ t y := by
  rcases isEmpty_or_nonempty Y with h₀ | h₀
  · simp
  have hc := inv_pos.mpr (h.mass_pos d.1)
  filter_upwards [k.tensor_bound n _ (half_pos hd),absorb_scale hc hd,
    self_mem_nhdsWithin] with t h₁ h₂ ht y hy x ι _ a
  obtain ⟨z,rfl⟩ := hy
  by_cases hx : x ∈ range p
  · obtain ⟨w,rfl⟩ := hx
    rw [h.scalar_bound z hc (h.inside d k ht w),
      if_neg (by rw [h.extended]; exact edist_ne_top _ _),h.finite]
    exact (mul_le_mul_of_nonneg_left (h₁ w z _) hc.le).trans (h₂ _)
  · simp only [h.off_tensor z (h.outside d k ht hx),sq,zero_mul,Finset.sum_const_zero,Real.sqrt_zero]
    split
    · exact le_rfl
    exact (Real.exp_pos _).le

end Part

end Components
end
end PolarHeat.Riemann
