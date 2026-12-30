/-
A single absolutely convergent exponential majorant for the function and all unit spatial derivatives.
-/
import PolarHeat.HighRates

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (D : Spectrum V ι) {r s t : ℝ} {x v : V}

omit [InnerProductSpace ℝ V] in
def majorSeries (D : Spectrum V ι) : HeatSeries ι where
  rate := D.rate
  coeff i := ‖D.coeff i‖ * (1 + (D.rate i + ‖D.freq i‖))
  nonneg := D.nonneg
  finite := D.finite
  summable t ht := by
    apply ((D.trace t ht).add (D.majorant_sum ht)).congr
    intro i
    unfold majorant
    ring

omit [InnerProductSpace ℝ V] in
lemma majorSeries_zero (h : ∀ i, r < D.rate i) (hs : s ≤ r) : D.majorSeries.mass s = 0 :=
  D.majorSeries.mass_zero s (fun i => (hs.trans_lt (h i)).ne')

omit [InnerProductSpace ℝ V] in
theorem majorSeries_limit (h : ∀ i, r < D.rate i) :
    Tendsto (fun t => exp (r*t) * D.majorSeries.value t) atTop (𝓝 0) := by
  have hx := D.majorSeries.asymptotic (a := r) (fun _ hs => D.majorSeries_zero h hs.le)
  rwa [D.majorSeries_zero h le_rfl] at hx

lemma mode_estimate (x : V) (i : ι) : |D.mode x i| ≤ ‖D.coeff i‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma mode_majorSeries (x : V) (i : ι) : |D.mode x i| ≤ D.majorSeries.coeff i := by
  refine (D.mode_estimate x i).trans ?_
  exact le_mul_of_one_le_right (norm_nonneg _)
    (le_add_of_nonneg_right (add_nonneg (D.nonneg i) (norm_nonneg _)))

end
end PolarHeat.Spectrum
