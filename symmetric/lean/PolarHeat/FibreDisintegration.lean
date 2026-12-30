/-
Disintegrate Riemannian probability along the covering into counting probabilities, with no regularity hypothesis on the covering group.
-/
import PolarHeat.FibreContraction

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

theorem centered (hg : Continuous g) (hh : (∫ x, g x ∂μ) = 0) :
    (∫ y, mean c g y ∂ν) = 0 := by
  obtain ⟨B,hB,hb,hm⟩ := k.minorant one_pos
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hc (x : X) : |g x| ≤ C := hC x (Set.mem_univ _)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hb.le) (sub_lt_self 1 hB)).mul_const C
  rw [zero_mul] at he
  exact abs_nonpos_iff.mp (ge_of_tendsto' he (geometric c k l one_pos hm hg hh hc))

theorem disintegrate (hg : Continuous g) :
    (∫ y, mean c g y ∂ν) = ∫ x, g x ∂μ := by
  haveI := k.volume.1
  haveI := l.volume.1
  let a := ∫ x, g x ∂μ
  have hz : (∫ x, g x - a ∂μ) = 0 := by
    rw [integral_sub (Walk.int hg μ) (integrable_const a)]
    simp [a]
  have he := centered c k l (show Continuous (fun x => g x-a) from
    hg.sub continuous_const) hz
  simp only [subtract] at he
  rw [integral_sub (Walk.int (continuous_mean c hg) ν) (integrable_const a)] at he
  simpa [a] using sub_eq_zero.mp he

end Fibre
end
end PolarHeat.Riemann
