/-
Rescale the restriction to an open component by its mass. All components have positive mass.
-/
import PolarHeat.ComponentLaplacian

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [CompactSpace X]
open scoped ENNReal

theorem support (h : ProbabilityVolume E μ) : μ.IsOpenPosMeasure := by
  haveI := h.1
  haveI := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  obtain ⟨ν,hν⟩ := raw E X
  rw [h.unique hν.probability]
  haveI := hν.locally_finite
  constructor
  intro U hU hu
  rw [Measure.smul_apply,smul_eq_mul]
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (hν.positive U hU hu).ne').ne'

def mass {Y : Type} (μ : Measure X) (p : Y → X) : ℝ := (μ (Set.range p)).toReal

def portion {Y : Type} [MeasurableSpace Y] (μ : Measure X) (p : Y → X) : Measure Y :=
  (μ (Set.range p))⁻¹ • μ.comap p

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

omit [IsManifold 𝓘(ℝ,E) ∞ Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)] in
theorem mass_pos [Nonempty Y] (v : ProbabilityVolume E μ) : 0 < mass μ p := by
  haveI := v.1
  haveI := support v
  exact ENNReal.toReal_pos (h.embedding.isOpen_range.measure_pos μ (Set.range_nonempty p)).ne'
    (measure_ne_top _ _)

end Part

end Components
end
end PolarHeat.Riemann
