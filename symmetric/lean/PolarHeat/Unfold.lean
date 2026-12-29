/-
Unfolding a periodization with the additive fundamental-domain
identity. Absolute integrability on the whole space supplies exactly
the domination required to interchange the cell integral and sum.
-/
import PolarHeat.Mean
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

open UnitAddTorus

omit [DecidableEq ι] in
lemma unwrap [MeasurableSpace V] [BorelSpace V] {g : V → ℂ}
    (hc : Continuous g) (hi : Integrable g) :
    (∫ x, g x) = ∫ x in ZSpan.fundamentalDomain b, ∑' z : periods b, g ((z : V) + x) := by
  haveI : VAddInvariantMeasure (periods b) V volume :=
    ⟨fun z A _ => measure_preimage_add volume (z : V) A⟩
  have hd := ZSpan.isAddFundamentalDomain b (volume : Measure V)
  let F := fun z : periods b => fun x : V => g ((z : V) + x)
  have hm (z) : AEStronglyMeasurable (F z) (volume.restrict (ZSpan.fundamentalDomain b)) :=
    (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have he : ∑' z : periods b, ∫⁻ x in ZSpan.fundamentalDomain b, ‖F z x‖ₑ ≠ ⊤ := by
    have h := hd.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)
    exact fun he => hi.hasFiniteIntegral.ne (h.trans he)
  exact (hd.integral_eq_tsum'' g hi).trans (integral_tsum hm he).symm

lemma wave (n : ι → ℤ) (x : V) :
    mFourier n (wrap b x) = Complex.exp ((↑(-2 * π * ⟪frequency b n, x⟫) : ℂ) * Complex.I) := by
  change (∏ i, _root_.fourier (n i) (wrap b x i)) = _
  rw [frequency_inner]
  simp only [wrap, fourier_coe_apply, chart_apply, Complex.ofReal_neg,
    Complex.ofReal_one, div_one, ← Complex.exp_sum]
  push_cast
  rw [mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

lemma wave_real (n : ι → ℤ) (x : V) :
    (mFourier n (wrap b x)).re = cos (2 * π * ⟪frequency b n, x⟫) := by
  rw [wave, Complex.exp_ofReal_mul_I_re, neg_mul, neg_mul, cos_neg]

lemma wave_neg (n : ι → ℤ) (x : V) :
    mFourier (-n) (wrap b x) = (Real.fourierChar (-⟪x, -frequency b n⟫) : ℂ) := by
  rw [wave, Real.fourierChar_apply, inner_neg_right, neg_neg, real_inner_comm (frequency b n) x,
    frequency_inner, frequency_inner]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib, mul_neg, neg_neg]
end
end PolarHeat
