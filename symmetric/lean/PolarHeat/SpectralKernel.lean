/-
Every derivative profile is an absolutely convergent heat series indexed with all multiplicities.
-/
import PolarHeat.SpectralSmooth
import PolarHeat.Midpoint
import PolarHeat.Obstruction

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)

def mode (x : V) (i : ι) : ℝ :=
  (D.coeff i * Complex.exp ((⟪D.freq i,x⟫ : ℂ) * Complex.I)).re

lemma term_re (t : ℝ) (x : V) (i : ι) :
    (D.term i (t,x)).re = D.mode x i * exp (-D.rate i * t) := by
  simp only [term,mode,phase_apply,Complex.exp_add,← Complex.ofReal_exp]
  rw [mul_comm Complex.I,mul_comm ((exp _ : ℝ) : ℂ),← mul_assoc]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

def series (x : V) : HeatSeries ι where
  rate := D.rate
  coeff := D.mode x
  nonneg := D.nonneg
  finite := D.finite
  summable t ht := ((Complex.reCLM.summable (D.term_sum (z := (t,x)) ht))).congr
    fun i => D.term_re _ _ i

lemma value (ht : 0 < t) (x : V) :
    D.profile t x = (D.series x).value t := by
  rw [profile,traceAt,Complex.re_tsum (D.term_sum ht)]
  exact tsum_congr fun i => D.term_re _ _ i

theorem regular {L : Submodule ℤ V} (h : ∀ t, 0 < t → Periodic L (D.profile t)) :
    RegularKernel L D.profile := by
  refine ⟨h,fun _ ht => (D.twice ht).of_le (by norm_num),?_⟩
  intro x v
  exact ⟨ι,(D.step (0,v)).series x,fun t ht =>
    (D.slope ht x v).trans ((D.step (0,v)).value ht x)⟩

theorem twice_regular {L : Submodule ℤ V} (h : ∀ t, 0 < t → Periodic L (D.profile t)) :
    TwiceRegular L D.profile := by
  refine ⟨h,fun _ ht => D.twice ht,?_⟩
  intro x v w
  exact ⟨ι,((D.step (0,w)).step (0,v)).series x,fun t ht =>
    (D.mixed ht x v w).trans (((D.step (0,w)).step (0,v)).value ht x)⟩

end Spectrum
end
end PolarHeat
