/-
Paired fourth-order remainder for the through-wall Gaussian, integrated with exact quadratic coefficient.
-/
import PolarHeat.EvenTaylor
import PolarHeat.GaussianAverage

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma symmetric_slice (h : ContDiff ℝ ∞ F) (k : HasCompactSupport F) :
    ∃ C : ℝ, 0 < C ∧ ∀ s r z, |F (s,r • z) + F (s,(-r) • z) - 2 * F (s,0) -
      r^2 * hess F s z z| ≤ C * r^4 * (1+‖z‖)^4 := by
  obtain ⟨C,hC,hb⟩ := symmetric_bound h k
  refine ⟨C,hC,fun s r z => ?_⟩
  have hh := hb (s,0) (spatial (r • z))
  rw [slice_hess h,show second (slice F s) 0 (r • z) (r • z) =
      r^2 * hess F s z z from by
        simp only [second,hess,map_smul,_root_.smul_apply,smul_eq_mul];ring] at hh
  simp only [spatial,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,zero_add,sub_zero,
    zero_sub] at hh
  rw [neg_smul]
  refine hh.trans ?_
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,mul_pow,
    Real.norm_eq_abs,show |r|^4 = r^4 by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,← pow_mul],← mul_assoc]
  gcongr
  simp

def remainder2 (F : ℝ × V → ℝ) (s r : ℝ) (z : V) :=
  F (s,r • z) + F (s,(-r) • z) - 2 * F (s,0) - r^2 * hess F s z z

lemma average_even (R : ι → Factor V) (q : V) (F : ℝ × V → ℝ) (s r : ℝ) :
    average R q F (-r) s = average R q F r s := by
  unfold average
  rw [← integral_neg_eq_self (fun z => density R q z * F (s,r • z))]
  simp only [density_neg,smul_neg,neg_smul]

lemma integrated_remainder (R : ι → Factor V) (q : V) (h : Continuous F)
    (k : HasCompactSupport F) (s r : ℝ) :
    (∫ z, density R q z * remainder2 F s r z) =
      2 * (average R q F r s - μ0 R q * F (s,0) - r^2 / 2 * trace2 R q F s) := by
  have h₁ := average_int R q h k r s
  have h₂ := average_int R q h k (-r) s
  have h₃ := (gauss_int R q (thru R q)).mul_const (2 * F (s,0))
  have h₄ := (form_int R q (hess F s)).const_mul (r^2)
  have he (z : V) : density R q z * remainder2 F s r z =
      density R q z * F (s,r • z) + density R q z * F (s,(-r) • z) -
      density R q z * (2 * F (s,0)) - r^2 * (density R q z * hess F s z z) := by
    unfold remainder2
    ring
  simp_rw [he]
  rw [integral_sub (f := fun z => density R q z * F (s,r • z) + density R q z * F (s,(-r) • z) - density R q z * (2 * F (s,0))) ((h₁.add h₂).sub h₃) h₄,
    integral_sub (f := fun z => density R q z * F (s,r • z) + density R q z * F (s,(-r) • z)) (h₁.add h₂) h₃,
    integral_add h₁ h₂,integral_mul_const,integral_const_mul]
  change average R q F r s + average R q F (-r) s - μ0 R q * _ - r^2 * trace2 R q F s = _
  rw [average_even]
  ring
end
end PolarHeat.Stratum
