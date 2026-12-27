/-
The positive weight t^(β−1) dt on the positive real line.
Its exponential moment at the first spectral rate is finite
for every β > 0.
-/
import CommonRay.Offsets
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {β : ℝ}

def rayVolume := volume.restrict (Set.Ioi (0:ℝ))

def powerDensity (β t : ℝ) := ENNReal.ofReal (t ^ (β-1))

def powerLaw (β : ℝ) := rayVolume.withDensity (powerDensity β)

theorem rayVolume_ne : rayVolume ≠ 0 := by
  intro he
  have hh := congrArg (fun μ : Measure ℝ => μ Set.univ) he
  simp [rayVolume] at hh

theorem rayVolume_pos : ∀ᵐ t ∂rayVolume, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

theorem power_measurable (β : ℝ) : Measurable (powerDensity β) :=
  (measurable_id.pow_const (β-1)).ennreal_ofReal

theorem power_finite (β : ℝ) : ∀ᵐ t ∂rayVolume, powerDensity β t < ⊤ :=
  ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem power_nonzero (β : ℝ) : powerLaw β ≠ 0 := by
  haveI := ae_neBot.mpr rayVolume_ne
  intro he
  have hh := (withDensity_eq_zero_iff (power_measurable β).aemeasurable).mp
    (show rayVolume.withDensity (powerDensity β) = 0 from he)
  obtain ⟨t,ht,ht'⟩ := (rayVolume_pos.and hh).exists
  exact (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos ht (β-1))).ne' ht'

theorem power_ae (β : ℝ) : ∀ᵐ t ∂rayVolume, (powerDensity β t).toReal = t ^ (β-1) :=
  rayVolume_pos.mono fun _ ht => ENNReal.toReal_ofReal (rpow_pos_of_pos ht _).le

theorem weight_le (hn : 2 ≤ n) (t : ℝ) :
    weight n 0 t ≤ exp (gap n) * fast n t := by
  rw [weight]
  split
  · exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr (gap_pos hn).le)
  rename_i ht
  rw [pow_zero,fast,← exp_add,one_le_exp_iff]
  nlinarith [gap_pos hn]

theorem power_integral (hn : 2 ≤ n) (hb : 0 < β) :
    Integrable (weight n 0) (powerLaw β) := by
  have hr : Integrable (fun t => t ^ (β-1) * fast n t) rayVolume := by
    simpa only [rpow_one,fast,neg_mul,mul_comm (gap n)] using!
      integrableOn_rpow_mul_exp_neg_mul_rpow (show -1 < β-1 by linarith)
        (le_refl (1:ℝ)) (gap_pos hn)
  rw [powerLaw,integrable_withDensity_iff (power_measurable β) (power_finite β)]
  refine (hr.const_mul (exp (gap n))).mono' ?_ ?_
  · exact ((weight_measurable n 0).mul (power_measurable β).ennreal_toReal).aestronglyMeasurable
  filter_upwards [rayVolume_pos,power_ae β] with t ht he
  have hp := rpow_pos_of_pos ht (β-1)
  rw [Real.norm_eq_abs,he,abs_of_nonneg (mul_nonneg (weight_unit n t).1 hp.le)]
  exact (mul_le_mul_of_nonneg_right (weight_le hn t) hp.le).trans_eq (by ring)

theorem power_admissible (hn : 2 ≤ n) (hb : 0 < β) : Admissible n (powerLaw β) :=
  Admissible.of_moment (power_nonzero β)
    ((withDensity_absolutelyContinuous rayVolume (powerDensity β)).ae_le rayVolume_pos)
    ⟨0,power_integral hn hb⟩

end
end HeatKernel.FirstFoot.CommonRay
