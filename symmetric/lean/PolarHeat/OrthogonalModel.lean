/-
A smooth full finite-dimensional orthogonal representation of all isometries of a compact Riemannian manifold.
-/
import PolarHeat.SignalImmersion
import PolarHeat.VolumeIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Representation Volume
variable [CompactSpace X] [Nonempty X]

theorem ProbabilityVolume.support [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (h : ProbabilityVolume E μ) : μ.IsOpenPosMeasure := by
  obtain ⟨ν,hν⟩ := raw_exists E X
  rw [h.unique hν.probability]
  haveI := hν.locally_finite
  constructor
  intro U hU hu
  rw [Measure.smul_apply,smul_eq_mul]
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (hν.positive U hU hu).ne').ne'

theorem ProbabilityVolume.invariant [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (h : ProbabilityVolume E μ) (e : X ≃ᵢ X) : μ.map e = μ :=
  (h.map E e).unique h

variable (E X)

/-- Equivariant smooth embedding for the full group of distance isometries. -/
theorem orthogonal_model :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : FiniteDimensional ℝ G) (f : X → G), Full E f := by
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := probability_exists E X
  haveI := hμ.1
  haveI := hμ.support
  obtain ⟨χ,hχ⟩ := Signal.small (E := E) (X := X)
  exact finite_model μ hμ.invariant (Signal.immersion hχ μ) (Signal.lift hμ.invariant χ)

end
end PolarHeat.Riemann
