/-
Summing absolute spectral coefficients costs one inverse power of time per spatial differentiation.
-/
import PolarHeat.JetBarrier
import PolarHeat.OffPoleSlope

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

namespace Spectrum
variable (D : Spectrum V ι) [FiniteDimensional ℝ V]

def envelope (t : ℝ) := ∑' i, ‖D.coeff i‖ * exp (-D.rate i * t)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma envelope_nonneg (t : ℝ) : 0 ≤ D.envelope t :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le

lemma below_trace (ht : 0 < t) (x : V) : |D.profile t x| ≤ D.envelope t := by
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm
    (D.term_sum (z := (t,x)) ht).norm).trans (le_of_eq ?_))
  exact tsum_congr fun i => D.term_norm i _

lemma envelope_eq (h : D.Positive) (ht : 0 < t) : D.envelope t = D.profile t 0 := by
  rw [D.value ht,HeatSeries.value]
  apply tsum_congr
  intro i
  change _ = D.mode 0 i * _
  rw [h.mode,inner_zero_right,cos_zero,mul_one]
  have he : ‖D.coeff i‖ = (D.coeff i).re := by
    conv => lhs;rw [← Complex.re_add_im (D.coeff i),h.real]
    simp [abs_of_nonneg (h.nonneg i)]
  rw [he];rfl

lemma envelope_step (ht : 0 < t) (v : V) :
    (D.step (0,v)).envelope t ≤ ((1+2/t)*‖v‖) * D.envelope (t/2) := by
  unfold envelope
  rw [← tsum_mul_left]
  refine ((D.step (0,v)).trace t ht).tsum_le_tsum ?_ ((D.trace _ (half_pos ht)).mul_left _)
  intro i
  change ‖D.coeff i * D.phase i (0,v)‖ * exp (-D.rate i*t) ≤ _
  have he : ‖D.phase i (0,v)‖ ≤ (D.rate i+1)*‖v‖ := by
    rw [D.phase_apply]
    simp only [mul_zero,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real]
    exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (D.size i) (norm_nonneg _))
  have hb : exp (-D.rate i*t) ≤ exp (-D.rate i * (t/2)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (half_lt_self ht).le (neg_nonpos.mpr (D.nonneg i)))
  have hc : (D.rate i+1)*exp (-D.rate i*t) ≤ (1+2/t)*exp (-D.rate i*(t/2)) := by
    linarith [D.decay ht i]
  rw [norm_mul]
  calc
    _ ≤ ‖D.coeff i‖ * ((D.rate i+1)*‖v‖) * exp (-D.rate i*t) := by gcongr
    _ = ‖D.coeff i‖ * ‖v‖ * ((D.rate i+1)*exp (-D.rate i*t)) := by ring
    _ ≤ ‖D.coeff i‖ * ‖v‖ * ((1+2/t)*exp (-D.rate i*(t/2))) := by gcongr
    _ = _ := by ring

end Spectrum
end
end PolarHeat
