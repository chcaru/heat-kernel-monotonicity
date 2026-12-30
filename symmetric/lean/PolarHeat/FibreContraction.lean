/-
Iterate a single heat step to force the integral of the counting mean of centred functions to vanish.
-/
import PolarHeat.FibreAction
import PolarHeat.CountingMean
import PolarHeat.MeanZeroAction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}

variable [CompactSpace X] (c : LocalCover p)

variable [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (k : HeatKernel E μ K) (l : HeatKernel F ν L)
    {t : ℝ}
include k l

variable {g : X → ℝ} {B C : ℝ}

set_option maxHeartbeats 550000 in
theorem geometric (ht : 0 < t) (hb : ∀ x y, B ≤ K t x y)
    (hg : Continuous g) (hh : (∫ x, g x ∂μ) = 0) (hc : ∀ x, |g x| ≤ C)
    (n : ℕ) : |∫ y, mean c g y ∂ν| ≤ (1-B)^n * C := by
  haveI := l.volume.1
  induction n generalizing g C with
  | zero =>
    simpa using (norm_integral_le_of_norm_le_const (μ := ν) (f := mean c g)
      (C := C) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact mean_bound c hc y))
  | succ n ih =>
    have hu : Continuous (action μ K g t) :=
      (k.solves g hg).continuous.comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨ht.le,Set.mem_univ _⟩)
    rw [←integral_step c k l hg ht,pow_succ,mul_assoc]
    exact ih hu ((k.preserves_integral hg ht).trans hh) (k.contract ht hb hg hh hc)

end Fibre
end
end PolarHeat.Riemann
