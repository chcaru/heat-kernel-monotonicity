/-
Integral and density formulas on the component, with the normalization made explicit.
-/
import PolarHeat.VolumeOnParts

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

open scoped ENNReal

theorem measurable : MeasurableEmbedding p := h.embedding.measurableEmbedding

theorem exchange (μ : Measure X) (f : X → ℝ) :
    ∫ y, f (p y) ∂portion μ p = (mass μ p)⁻¹ * ∫ x in Set.range p, f x ∂μ := by
  rw [portion,integral_smul_measure,← h.measurable.integral_map f,h.measurable.map_comap,
    smul_eq_mul,ENNReal.toReal_inv]
  rfl

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem density_eq [FiniteDimensional ℝ E] (y : Y) {z : E}
    (hz : z ∈ (chartAt E y).target) : density E y z = density E (p y) z := by
  unfold density
  have he : gram E y z = gram E (p y) z := by
    ext i j
    exact congrArg (fun G : Form E =>
      G (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) (h.form y z hz)
  rw [he]

end Part

end Components
end
end PolarHeat.Riemann
