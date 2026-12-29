/-
Integration against translated waves preserves the spectral trace bounds.
-/
import PolarHeat.SpectralSmooth
import PolarHeat.PeriodAverage

open MeasureTheory Filter Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} (D : Spectrum E ι)

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (f : E → ℝ)


def average (ν : Measure E) : Spectrum E ι where
  rate := D.rate
  freq i := -D.freq i
  coeff i := ∫ y, D.term i (0,y) * f y ∂ν
  energy i := by rw [norm_neg]; exact D.energy i
  finite := D.finite
  trace t ht := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)
      _ ((D.trace t ht).mul_right (∫ y, ‖f y‖ ∂ν))
    intro i
    have h := norm_integral_le_integral_norm (fun y => D.term i (0,y) * f y) (μ := ν)
    simp only [norm_mul,term_norm,Complex.norm_real,mul_zero,exp_zero,mul_one,integral_const_mul] at h
    rw [mul_right_comm (‖D.coeff i‖)]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le

omit [BorelSpace E] in
lemma average_term (i : ι) (t : ℝ) (x : E) :
    (D.average f ν).term i (t,x) = ∫ y, D.term i (t,y-x) * f y ∂ν := by
  rw [term]
  change (∫ y, D.term i (0,y) * f y ∂ν) * _ = _
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mul_right_comm,term,term,mul_assoc (D.coeff i),← Complex.exp_add]
  simp only [phase_apply,average,inner_neg_left,inner_sub_right]
  push_cast
  ring_nf

end
end PolarHeat.Spectrum
