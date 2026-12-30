/-
Integrability of all polynomial Gaussian moments and a polynomial bound for cone weights.
-/
import PolarHeat.ConeHomogeneity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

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

def bell (x : V) := exp (-(‖x‖^2)/4)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma bell_pos (x : V) : 0 < bell x := exp_pos _

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma bell_cont : Continuous (bell : V → ℝ) := by unfold bell; fun_prop

lemma soft_gaussian : Integrable (fun x : V => exp (-(‖x‖^2)/8)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((1/8:ℝ):ℂ)) (by simp) 0 (0:V)
  convert! h.norm using 1
  ext x
  rw [Complex.norm_exp]
  simp [← Complex.ofReal_pow]
  ring

private lemma power_bound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * exp (-(x^2)/4) ≤
      (16^n * n.factorial * exp (1/8)) * exp (-(x^2)/8) := by
  have hh := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp ((1+x^2)/8) (by positivity) n)
  calc
    _ ≤ (16 * ((1+x^2)/8))^n * exp (-(x^2)/4) := by
      gcongr
      nlinarith [sq_nonneg (x - 1/2)]
    _ ≤ 16^n * (exp ((1+x^2)/8) * n.factorial) * exp (-(x^2)/4) := by
      rw [mul_pow]
      gcongr
    _ = _ := by
      rw [show (1+x^2)/8 = 1/8 + x^2/8 by ring,exp_add,
        show -(x^2)/4 = -(x^2/8) + -(x^2)/8 by ring,exp_add,exp_neg]
      field_simp

theorem gaussian_powers (n : ℕ) :
    Integrable (fun x : V => (1+‖x‖)^n * bell x) := by
  refine (soft_gaussian.const_mul ((16:ℝ)^n * n.factorial * exp (1/8))).mono'
    ((show Continuous (fun x : V => (1+‖x‖)^n * bell x) from
      (by have := bell_cont (V := V); fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (bell_pos x).le)]
  exact power_bound ‖x‖ (norm_nonneg _) n

omit [MeasurableSpace V] [BorelSpace V] [Fintype ι] in
lemma weight_bound (R : ι → Factor V) (q : V) (J : Finset ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, weight R q J x ≤ C * (1+‖x‖)^height R J := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) 1).exists_bound_of_continuousOn
    (weight_lip R q J).continuous.continuousOn
  refine ⟨|C|+1,by positivity,fun x => ?_⟩
  have hh := hC ((1+‖x‖)⁻¹ • x) (by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith)
  rw [weight_scale R q J x (by positivity),Real.norm_of_nonneg
    (mul_nonneg (by positivity) (weight_nonneg ..)),inv_pow,inv_mul_le_iff₀ (by positivity)] at hh
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (by positivity))
end
end PolarHeat.Stratum
