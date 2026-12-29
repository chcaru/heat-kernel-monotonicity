/-
The trace bound implies analyticity on every ray. A positive Fourier expansion gives a strict peak.
-/
import PolarHeat.SpectralKernel
import PolarHeat.NoPlateau

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)

omit [FiniteDimensional ℝ V] in
lemma damping (ht : 0 < t) (x : V) (i : ι) :
    -D.rate i * t + |⟪D.freq i,x⟫| ≤ -D.rate i * (t/2) + ‖x‖^2/(2*t) := by
  have he := mul_nonneg (sub_nonneg.mpr (D.energy i)) (sq_nonneg t)
  have ha := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (D.freq i) x) ht.le
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t * ‖D.freq i‖ - ‖x‖)]

omit [FiniteDimensional ℝ V] in
lemma absolute (ht : 0 < t) (x : V) :
    Summable fun i => |(D.coeff i).re * exp (-D.rate i * t)| * exp |⟪D.freq i,x⟫| := by
  refine Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le) ?_
    ((D.trace _ (half_pos ht)).mul_right (exp (‖x‖ ^ 2 / (2*t))))
  intro i
  rw [abs_mul,abs_of_pos (exp_pos _),mul_assoc,← exp_add,
    mul_assoc,← exp_add]
  exact mul_le_mul (Complex.abs_re_le_norm _) (exp_le_exp.mpr (D.damping ht x i))
    (exp_pos _).le (norm_nonneg _)

structure Positive : Prop where
  real : ∀ i, (D.coeff i).im = 0
  nonneg : ∀ i, 0 ≤ (D.coeff i).re

variable {D}

omit [FiniteDimensional ℝ V] in
lemma Positive.mode (h : D.Positive) (x : V) (i : ι) :
    D.mode x i = (D.coeff i).re * cos ⟪D.freq i,x⟫ := by
  simp [Spectrum.mode,h.real]

theorem Positive.analytic (h : D.Positive) (ht : 0 < t) (x : V) :
    AnalyticOnNhd ℝ (fun u : ℝ => D.profile t (u • x)) Set.univ := by
  convert! analytic_cos_series _ _ (D.absolute ht x) using 1
  funext u
  rw [D.value ht,HeatSeries.value]
  refine tsum_congr fun i => ?_
  change D.mode (u • x) i * exp (-D.rate i * t) = _
  rw [h.mode,real_inner_smul_right,mul_comm u,mul_right_comm]

theorem Positive.maximum (h : D.Positive) (ht : 0 < t) (x : V)
    (hne : ∃ u : ℝ, 0 < u ∧ D.profile u x ≠ D.profile u 0) :
    D.profile t x < D.profile t 0 := by
  obtain ⟨u,hu,he⟩ := hne
  rw [D.value hu,D.value hu] at he
  obtain ⟨i,hi⟩ : ∃ i, D.mode x i ≠ D.mode 0 i := by
    by_contra! hn
    exact he (tsum_congr fun j => congrArg (· * exp (-D.rate j * u)) (hn j))
  have hb (i : ι) : D.mode x i ≤ D.mode 0 i := by
    rw [h.mode,h.mode,inner_zero_right,cos_zero]
    exact mul_le_mul_of_nonneg_left (cos_le_one _) (h.nonneg i)
  rw [D.value ht,D.value ht]
  exact Summable.tsum_lt_tsum (i := i)
    (fun j => mul_le_mul_of_nonneg_right (hb j) (exp_pos _).le)
    (mul_lt_mul_of_pos_right ((hb i).lt_of_ne hi) (exp_pos _))
    ((D.series x).summable t ht) ((D.series 0).summable t ht)

end Spectrum
end
end PolarHeat
