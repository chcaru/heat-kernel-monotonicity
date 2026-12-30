/-
Use continuity at the two initial faces to obtain heat duality for continuous initial data.
-/
import PolarHeat.BalancedHeatPair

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

variable [CompactSpace X] {U V : ℝ → X → ℝ} {a b t s C : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Solution
variable (h : Solution E U) (k : Solution E V) (m : ProbabilityVolume E μ)
include h k m

theorem balance (ht : 0 < t) :
    (∫ x, U t x * V 0 x ∂μ) = ∫ x, U 0 x * V t x ∂μ := by
  haveI := m.1
  let f := fun r => ∫ x, U r x * V (t-r) x ∂μ
  have hc : ContinuousOn f (Set.Icc 0 t) := by
    rw [continuousOn_iff_continuous_restrict]
    have hu : Continuous (fun z : Set.Icc 0 t × X => U z.1 z.2) :=
      h.continuous.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun z => ⟨z.1.property.1,Set.mem_univ _⟩)
    have hv : Continuous (fun z : Set.Icc 0 t × X => V (t-z.1) z.2) :=
      k.continuous.comp_continuous
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
        (fun z => ⟨sub_nonneg.mpr z.1.property.2,Set.mem_univ _⟩)
    simpa only [setIntegral_univ] using! continuous_parametric_integral_of_continuous
      (μ := μ) (f := fun (r : Set.Icc 0 t) x => U r x * V (t-r) x) (hu.mul hv) isCompact_univ
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht hc
    (fun _ hs => h.pair_derivative k m hs)
  have hz := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_pos.mpr ht).ne')
  simpa only [f,sub_self,sub_zero] using! hz
end Solution
end
end PolarHeat.Riemann
