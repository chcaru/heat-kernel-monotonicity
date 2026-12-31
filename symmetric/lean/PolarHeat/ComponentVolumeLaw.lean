/-
The normalized restriction of the given measure is precisely the probability volume of the induced tensor.
-/
import PolarHeat.ComponentIntegrals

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

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [Nonempty Y]

theorem volume (v : ProbabilityVolume E μ) : ProbabilityVolume E (portion μ p) := by
  haveI := v.1
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hm := h.mass_pos v
  have hp : μ (Set.range p) ≠ 0 := by
    intro he
    simp [mass,he] at hm
  obtain ⟨C,hC,hu⟩ := v.2
  refine ⟨⟨?_⟩,⟨(mass μ p)⁻¹*C,by positivity,?_⟩⟩
  · rw [portion,Measure.smul_apply,smul_eq_mul,h.measurable.comap_apply,Set.image_univ,
      ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  intro y U ho ht
  have he : p '' ((chartAt E y).symm '' U) = (chartAt E (p y)).symm '' U := by
    rw [Set.image_image]
    exact Set.EqOn.image_eq (fun z hz => h.backward y _ (ht hz))
  rw [portion,Measure.smul_apply,smul_eq_mul,h.measurable.comap_apply,he,
    hu _ _ ho (ht.trans (h.target y))]
  simp_rw [mul_assoc,ENNReal.ofReal_mul (inv_pos.mpr hm).le,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc : ENNReal.ofReal (mass μ p)⁻¹ = (μ (Set.range p))⁻¹ := by
    rw [mass,← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp)]
  rw [hc]
  congr 1
  exact setLIntegral_congr_fun ho.measurableSet fun z hz => by rw [h.density_eq y (ht hz)]

end Part

end Components
end
end PolarHeat.Riemann
