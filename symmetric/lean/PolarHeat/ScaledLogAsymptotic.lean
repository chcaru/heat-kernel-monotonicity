/-
Uniform logarithmic equivalent for the heat kernel multiplied by any positive constant, with no symmetry assumption.
-/
import PolarHeat.CompactLower
import PolarHeat.CompactGaussian
import PolarHeat.AbsorbVolumeScale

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

open Bridge Real Metric

theorem scaled_log {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, |4*t * log (c * K t x y) + dist x y ^ 2| < ε := by
  obtain ⟨A,hA,ha⟩ := k.global_lower
  have h : Tendsto (fun t : ℝ => 4*t * log (c*A)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun t => 4*t * log (c*A))).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  filter_upwards [ha,k.global_upper _ (half_pos (half_pos he)),
    Components.absorb_scale hc (half_pos he),h.eventually (lt_mem_nhds (neg_lt_zero.mpr he)),
    Ioo_mem_nhdsGT one_pos] with t ht hu hs hh hp x y
  have h₁ : 0 < t := hp.1
  have hw := ht x y
  rw [scale,Bridge.energy,show dist x y ^ 2 / 2 / (2*t) = dist x y ^ 2 / (4*t) by ring] at hw
  have hl : c*A ≤ exp (dist x y ^ 2 / (4*t)) * (c * K t x y) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [mul_assoc] at hw
    exact hw.trans (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (k.nonneg h₁ _ _))
      (rpow_le_one h₁.le hp.2.le (by unfold halfDim; positivity)))
  have h₀ := pos_of_mul_pos_right ((mul_pos hc hA).trans_le hl) (exp_pos _).le
  refine abs_lt.mpr ⟨hh.trans_le ?_,?_⟩
  · have hj := mul_le_mul_of_nonneg_left (log_le_log (mul_pos hc hA) hl) (by positivity : 0 ≤ 4*t)
    rwa [log_mul (exp_pos _).ne' h₀.ne',log_exp,mul_add,mul_div_cancel₀ _ (by positivity : 4*t ≠ 0),
      add_comm] at hj
  · have hb := log_le_log h₀ ((mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hu x y)) hc.le).trans (hs _))
    rw [log_exp,le_div_iff₀' (by positivity : 0 < 4*t)] at hb
    linarith

end HeatKernel
end
end PolarHeat.Riemann
