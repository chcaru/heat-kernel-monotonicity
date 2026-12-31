/-
Identify the two conventional point-source problems, including the weak initial condition.
-/
import PolarHeat.RawVolumeUnique
import PolarHeat.SourceRescaling
import PolarHeat.LeviHeatEquation

open Bundle Manifold MeasureTheory Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] {α μ : Measure X} {u : ℝ → X → ℝ} {o : X}

variable [BorelSpace X] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Levi Volume

theorem Volume.Raw.source {C : Connection E X} (a : Raw E α) (m : ProbabilityVolume E μ)
    (h : IsLevi C) :
    PointHeat C α o u ↔ PointHeat C μ o (fun t x => α.real univ * u t x) := by
  haveI : Nonempty X := ⟨o⟩
  rw [h.point_heat,h.point_heat]
  obtain ⟨hn,hr⟩ := a.normalize m
  refine ⟨fun d => d.scale hr,fun d => ?_⟩
  have hd := d.scale hn
  have hv : (α univ).toReal ≠ 0 := a.mass.ne'
  simpa only [measureReal_def,ENNReal.toReal_inv,← mul_assoc,inv_mul_cancel₀ hv,one_mul] using hd

theorem Volume.Raw.ordinary {C : Connection E X} (a : Raw E α) (m : ProbabilityVolume E μ)
    (h : IsLevi C) (d : PointHeat C μ o u) :
    PointHeat C α o (fun t x => (α.real univ)⁻¹ * u t x) := by
  have hd := (h.point_heat.mp d).scale (a.normalize m).1
  rw [h.point_heat]
  simpa only [measureReal_def,ENNReal.toReal_inv] using hd

end
end PolarHeat.Riemann
