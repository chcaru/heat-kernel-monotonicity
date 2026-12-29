/-
The integrated Fourier coefficients give the convolution at every positive time.
-/
import PolarHeat.WaveAverage

open MeasureTheory Filter Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} (D : Spectrum E ι)

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (f : E → ℝ)


lemma translated_integral (hf : Integrable f ν) (i : ι) (t : ℝ) (x : E) :
    Integrable (fun y => D.term i (t,y-x) * (f y : ℂ)) ν := by
  have h : Continuous (fun y => D.term i (t,y-x)) := by unfold term; fun_prop
  apply (hf.norm.const_mul (‖D.coeff i‖ * exp (-D.rate i * t))).mono'
    (h.aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable)
  filter_upwards with y
  change ‖D.term i (t,y-x) * (f y : ℂ)‖ ≤ _
  simp only [norm_mul,Complex.norm_real,term_norm,le_refl]

theorem average_profile [Countable ι] (hf : Integrable f ν) {t : ℝ} (ht : 0 < t) (x : E) :
    (D.average f ν).profile t x = ∫ y, D.profile t (y-x) * f y ∂ν := by
  let F := fun (i : ι) (y : E) => (D.term i (t,y-x) * f y).re
  have hi (i : ι) : Integrable (F i) ν := (D.translated_integral f hf i t x).re
  have hs : Summable (fun i => ∫ y, ‖F i y‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((D.trace t ht).mul_right (∫ y, ‖f y‖ ∂ν))
    intro i
    rw [← integral_const_mul]
    apply integral_mono (hi i).norm (hf.norm.const_mul _)
    intro y
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,D.term_norm,Complex.norm_real])
  rw [profile,traceAt,Complex.re_tsum ((D.average f ν).term_sum ht)]
  refine Eq.trans ?_ ((integral_tsum_of_summable_integral_norm hi hs).trans ?_)
  · apply tsum_congr
    intro i
    rw [average_term]
    exact (Complex.reCLM.integral_comp_comm (D.translated_integral f hf i t x)).symm
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    profile,traceAt,Complex.re_tsum (D.term_sum (z := (t,y-x)) ht),tsum_mul_right]

end
end PolarHeat.Spectrum
