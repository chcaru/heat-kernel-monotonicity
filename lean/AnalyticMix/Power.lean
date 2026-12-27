/-
Reduction to a one-dimensional power integral, with equality on the
nonintegrable side at the critical exponent.
-/
import AnalyticMix.Pole
import CommonRay.Fractional
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

theorem power_test (n : ℕ) (β : ℝ) : FinitePole n (powerLaw β) ↔ exponent n < β := by
  have hf : ∀ᵐ t ∂rayVolume.restrict (Set.Ioo (0:ℝ) 1), powerDensity β t < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have he : rayVolume.restrict (Set.Ioo (0:ℝ) 1) = volume.restrict (Set.Ioo (0:ℝ) 1) := by
    rw [rayVolume,Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (show Set.Ioo (0:ℝ) 1 ⊆ Set.Ioi 0 from fun _ ht => ht.1)]
  have hw := intervalIntegral.integrableOn_Ioo_rpow_iff
    (s := -exponent n + (β-1)) (t := (1:ℝ)) zero_lt_one
  rw [FinitePole,IntegrableOn,powerLaw,restrict_withDensity measurableSet_Ioo,
    integrable_withDensity_iff (power_measurable β) hf,he]
  refine (integrable_congr ?_).trans (hw.trans (by constructor <;> intro <;> linarith))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  rw [singularity,powerDensity,ENNReal.toReal_ofReal (rpow_pos_of_pos ht.1 _).le,
    rpow_add ht.1]

theorem power_centering (hn : 2 ≤ n) (hb : 0 < β) :
    Centering n (powerLaw β) (fun _ => 1) := by
  refine ⟨power_admissible hn hb,(power_integral hn hb).mono'
    ((offset_measurable _).sub measurable_const).aestronglyMeasurable ?_⟩
  filter_upwards with t
  rw [CommonRay.offset,CommonRay.weight]
  split
  · simpa only [sub_self,norm_zero,CommonRay.fast] using (exp_pos (-t*CommonRay.gap n)).le
  simp

theorem power_eq (β : ℝ) (g : SU n) :
    potential β g = (Gamma β)⁻¹ * renormalized (powerLaw β) (fun _ => 1) g := by
  rw [potential,renormalized,powerLaw,
    integral_withDensity_eq_integral_toReal_smul (power_measurable β) (power_finite β),
    div_eq_inv_mul]
  refine congrArg ((Gamma β)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [power_ae β] with t ht
  rw [ht,smul_eq_mul]

end
end HeatKernel.FirstFoot.AnalyticMix
