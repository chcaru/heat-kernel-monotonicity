/-
Fourier-side directional derivatives and their physical-time
Dirichlet series. The exponents include the full 4π² factor.
-/
import PolarHeat.Poisson
import PolarHeat.Rigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

variable {t : ℝ}

def waveDiff (n : ι → ℤ) (x : V) : StrongDual ℝ V :=
  -sin (angle b n x) • ((2 * π) • InnerProductSpace.toDual ℝ V (frequency b n))

lemma waveDiff_bound (n : ι → ℤ) (x : V) :
    ‖waveDiff b n x‖ ≤ 2 * π * ‖frequency b n‖ := by
  unfold waveDiff
  rw [norm_smul, norm_neg, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (show 0 ≤ 2 * π by positivity), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)

lemma wave_diff (n : ι → ℤ) (x : V) :
    HasFDerivAt (fun y => cos (angle b n y)) (waveDiff b n x) x :=
  (((InnerProductSpace.toDual ℝ V (frequency b n)).hasFDerivAt).const_mul (2 * π)).cos

lemma dexp_sum (ht : 0 < t) :
    Summable fun n => exp (-eig b n * t) * (2 * π * ‖frequency b n‖) := by
  refine ((freq_moments b 1 (show 0 < 4 * π ^ 2 * t by positivity)).mul_left (2 * π)).congr ?_
  intro n
  rw [eig, pow_one,
    show -(4 * π ^ 2 * t) * ‖frequency b n‖ ^ 2 = -(4 * π ^ 2 * ‖frequency b n‖ ^ 2) * t by ring]
  ring

lemma dexp_bound (t : ℝ) (n : ι → ℤ) (x : V) :
    ‖exp (-eig b n * t) • waveDiff b n x‖ ≤ exp (-eig b n * t) * (2 * π * ‖frequency b n‖) := by
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (waveDiff_bound b n x) (exp_pos _).le

lemma dexp_summable (ht : 0 < t) (x : V) :
    Summable fun n => exp (-eig b n * t) • waveDiff b n x :=
  Summable.of_norm_bounded (dexp_sum b ht) fun n => dexp_bound b t n x

def dspectral (t : ℝ) (x : V) := ∑' n, exp (-eig b n * t) • waveDiff b n x

lemma spectral_deriv (ht : 0 < t) (x : V) : HasFDerivAt (spectral b t) (dspectral b t x) x :=
  hasFDerivAt_tsum (f := fun n y => exp (-eig b n * t) * cos (angle b n y))
    (f' := fun n y => exp (-eig b n * t) • waveDiff b n y) (dexp_sum b ht)
    (fun n y => (wave_diff b n y).const_mul _) (dexp_bound b t) (summable_cos b ht x) x

def spectralSeries (x v : V) : HeatSeries (ι → ℤ) where
  rate := eig b
  coeff n := waveDiff b n x v
  nonneg n := by unfold eig; positivity
  finite := eig_finite b
  summable t ht := by
    refine ((ContinuousLinearMap.apply ℝ ℝ v).summable (dexp_summable b ht x)).congr fun n => ?_
    simp [mul_comm]

lemma dspectral_series (ht : 0 < t) (x v : V) :
    dspectral b t x v = (spectralSeries b x v).value t := by
  refine ((ContinuousLinearMap.apply ℝ ℝ v).map_tsum (dexp_summable b ht x)).trans ?_
  exact tsum_congr fun n => by simp [spectralSeries, mul_comm]


theorem dpoisson [MeasurableSpace V] [BorelSpace V] (ht : 0 < t) (x v : V) :
    dtheta (periods b) (4 * t)⁻¹ x v =
      poissFactor b (4 * t)⁻¹ * (spectralSeries b x v).value t := by
  have he := theta_deriv (periods b) (show 0 < (4 * t)⁻¹ by positivity) x
  rw [poisson_physical b ht] at he
  rw [← dspectral_series b ht, he.unique ((spectral_deriv b ht x).const_mul _)]
  rfl
end
end PolarHeat
