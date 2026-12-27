/-
Analyticity off the pole and the exact critical exponent for
fractional kernels, including the Green case.
-/
import AnalyticMix.Average
import AnalyticMix.Extension
import AnalyticMix.Power
import CommonRay.Fractional

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

theorem at_identity (hn : 2 ≤ n) (hb : 0 < β) :
    IntegrableOn (fun t => t ^ (β-1) * (density t (1:SU n) - 1)) (Set.Ioi (0:ℝ)) ↔
      exponent n < β := by
  have hi := (centering_at_pole hn (power_centering hn hb)).trans (power_test n β)
  rw [powerLaw,integrable_withDensity_iff (power_measurable β) (power_finite β)] at hi
  refine (integrable_congr ?_).trans hi
  filter_upwards [power_ae β] with t ht
  rw [ht,mul_comm]

theorem mellin_analytic (hn : 2 ≤ n) (h : Axes X) (hb : 0 < β) (hg : g ≠ 1) :
    AnalyticAt ℝ (fun z => potential β (h.patch g z)) 0 := by
  have he := (analyticAt_const (v := (Gamma β)⁻¹)).mul
    (AnalyticMix.centered hn h (power_centering hn hb) hg)
  exact he.congr (Eventually.of_forall fun z => (power_eq β (h.patch g z)).symm)

theorem mellin_divergence (hn : 2 ≤ n) (hb : 0 < β) (hd : β ≤ exponent n) :
    Tendsto (potential β) (𝓝[≠] (1:SU n)) atTop := by
  have hr := infinite_limit hn (power_centering hn hb) (mt (power_test n β).mp hd.not_gt)
  exact (hr.const_mul_atTop (inv_pos.mpr (Gamma_pos_of_pos hb))).congr'
    (Eventually.of_forall fun x => (power_eq β x).symm)

theorem mellin_continuous (hn : 2 ≤ n) (hb : 0 < β) (hd : exponent n < β) :
    Continuous (potential β : SU n → ℝ) := by
  rw [funext (power_eq (n := n) β)]
  exact continuous_const.mul (finite_continuous hn (power_centering hn hb)
    ((power_test n β).mpr hd))

theorem mellin_extension (hn : 2 ≤ n) (hb : 0 < β) :
    Extends (potential β : SU n → ℝ) ↔ exponent n < β := by
  refine ⟨fun hh => ?_,fun hf => Extends.of_continuous (mellin_continuous hn hb hf)⟩
  by_contra! hd
  exact no_extension hn (mellin_divergence hn hb hd) hh

theorem green_divergence (hn : 2 ≤ n) :
    Tendsto (fun g => ∫ t in Set.Ioi (0:ℝ), density t g - 1) (𝓝[≠] (1:SU n)) atTop := by
  have hv : 2 ≤ n^2-1 := by
    have hv := Nat.pow_le_pow_left hn 2
    omega
  have hh : 1 ≤ exponent n := by
    rw [exponent,le_div_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
    exact_mod_cast hv
  refine (mellin_divergence hn zero_lt_one hh).congr' (Eventually.of_forall fun x => ?_)
  simp only [potential,sub_self,rpow_zero,one_mul,Gamma_one,div_one]

end
end HeatKernel.FirstFoot.AnalyticMix
