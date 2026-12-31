/-
Inverting the scaled lower bound on the whole compact space.
-/
import PolarHeat.WeightBroadening
import PolarHeat.CompactLower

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

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real Bridge
namespace HeatKernel
include k

lemma weight_bound :
    ∃ A > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      comparisonWeight (halfDim E) t (dist x y ^ 2) ≤ A*K t x y := by
  obtain ⟨a,ha,h⟩ := k.global_lower
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t ht (hp : 0 < t) x y
  have hh := ht x y
  rw [scale,Bridge.energy,show dist x y ^ 2 / 2 / (2*t) = dist x y ^ 2 / (4*t) by ring] at hh
  rw [comparisonWeight,neg_div,exp_neg,rpow_neg hp.le,← mul_inv,
    le_inv_mul_iff₀ ha,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (K t x y)]
  exact hh

theorem broadened :
    ∃ A > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      (t+dist x y ^ 2)*comparisonWeight (halfDim E) t (dist x y ^ 2) ≤ A*t*K (2*t) x y := by
  obtain ⟨a,ha,h⟩ := k.weight_bound
  refine ⟨(9*(2:ℝ)^halfDim E)*a,by positivity,?_⟩
  have he : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto
        0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos (by norm_num) ht
  filter_upwards [he.eventually h,self_mem_nhdsWithin] with t ht (hp : 0 < t) x y
  exact (Comparison.broaden hp x y).trans ((mul_le_mul_of_nonneg_left
    (ht x y) (by positivity)).trans_eq (by ring))

end HeatKernel

end
end PolarHeat.Riemann
