/-
Normalize the two raw volumes separately. The coefficient is global even for different numbers of sheets over different components.
-/
import PolarHeat.CoverRawIntegral
import PolarHeat.VolumeUnique

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

open Sheets
open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α μ : Measure X} {β ν : Measure Y}

variable [CompactSpace X] [CompactSpace Y]

include c

theorem probability_integral (a : Raw E α) (d : Raw F β)
    (m : ProbabilityVolume E μ) (n : ProbabilityVolume F ν)
    {g : X → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂μ) =
      (β.real univ / α.real univ) * ∫ z, Sheets.total c.2.1 g z ∂ν := by
  haveI := m.1
  haveI := n.1
  haveI := nonempty_of_isProbabilityMeasure μ
  haveI := nonempty_of_isProbabilityMeasure ν
  haveI := d.locally_finite
  have hp : 0 < (β univ).toReal :=
    ENNReal.toReal_pos (d.positive _ isOpen_univ univ_nonempty).ne' (measure_ne_top β univ)
  rw [m.unique a.probability,n.unique d.probability,integral_smul_measure,integral_smul_measure,
      c.raw_integral a d hg]
  simp only [measureReal_def,ENNReal.toReal_inv,smul_eq_mul]
  rw [div_eq_mul_inv,mul_mul_mul_comm,mul_inv_cancel₀ hp.ne',one_mul]

end RiemannianCover
end
end PolarHeat.Riemann
