/-
Poisson summation for the Euclidean heat kernel at all points,
for an arbitrary full lattice in arbitrary finite dimension.
The spectral kernel has constant coefficient one.
-/
import PolarHeat.Transform

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

open UnitAddTorus

def angle (n : ι → ℤ) (x : V) : ℝ := 2 * π * ⟪frequency b n, x⟫

def eig (n : ι → ℤ) : ℝ := 4 * π ^ 2 * ‖frequency b n‖ ^ 2

def spectral (t : ℝ) (x : V) : ℝ :=
  ∑' n, exp (-eig b n * t) * cos (angle b n x)

lemma eig_finite (R : ℝ) : {n | eig b n ≤ R}.Finite := by
  have he := (finite_rate (periods (reciprocal b)) (show 0 < 4 * π ^ 2 by positivity)
    (0 : V) R).preimage (freq_injective b).injOn
  simpa only [Set.preimage_setOf_eq, freq, zero_sub, norm_neg, eig] using he

lemma spectral_sum {t : ℝ} (ht : 0 < t) : Summable (fun n => exp (-eig b n * t)) := by
  refine (freq_sum b (show 0 < 4 * π ^ 2 * t by positivity)).congr fun n => ?_
  rw [eig]
  congr 1
  ring

lemma summable_cos {t : ℝ} (ht : 0 < t) (x : V) :
    Summable (fun n => exp (-eig b n * t) * cos (angle b n x)) := by
  refine Summable.of_norm_bounded (spectral_sum b ht) ?_
  intro n
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

lemma poisson [MeasurableSpace V] [BorelSpace V] {s : ℝ} (hs : 0 < s) (x : V) :
    theta (periods b) s x = poissFactor b s * spectral b (4 * s)⁻¹ x := by
  have ht : 0 < (4 * s)⁻¹ := by positivity
  obtain ⟨f, hf⟩ := wrap_descend b hs
  have he (n : ι → ℤ) :
      mFourierCoeff f n = ((poissFactor b s * exp (-eig b n * (4 * s)⁻¹) : ℝ) : ℂ) := by
    rw [heat_coeff b hs n hf, bell, eig]
    have e : -(π ^ 2 / s) * ‖frequency b n‖ ^ 2 =
        -(4 * π ^ 2 * ‖frequency b n‖ ^ 2) * (4 * s)⁻¹ := by
      field_simp
    rw [e]
  have hm : Summable (mFourierCoeff f) :=
    (Complex.summable_ofReal.mpr ((spectral_sum b ht).mul_left (poissFactor b s))).congr
      fun n => (he n).symm
  have H := Complex.hasSum_re (hasSum_mFourier_series_apply_of_summable hm (wrap b x))
  rw [hf, Complex.ofReal_re] at H
  symm
  rw [spectral, ← tsum_mul_left]
  refine (H.congr_fun ?_).tsum_eq
  intro n
  rw [he, smul_eq_mul, Complex.re_ofReal_mul, wave_real, mul_assoc]
  rfl


/-- Precise normalization at physical time t. -/
theorem poisson_physical [MeasurableSpace V] [BorelSpace V] {t : ℝ} (ht : 0 < t) :
    theta (periods b) (4 * t)⁻¹ = fun x =>
      poissFactor b (4 * t)⁻¹ * spectral b t x := by
  ext x
  rw [poisson b (by positivity : 0 < (4 * t)⁻¹)]
  rw [show (4 * (4 * t)⁻¹)⁻¹ = t by field_simp]
end
end PolarHeat
