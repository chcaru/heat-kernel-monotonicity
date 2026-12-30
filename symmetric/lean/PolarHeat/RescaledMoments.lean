/-
Mean zero, vanishing odd moments and the full rescaled covariance tensor.
-/
import PolarHeat.RescaledThroughLaw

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

variable {b : ContDiffBump (0:V)} {ℓ : V →L[ℝ] ℝ}

theorem tilted_odd (R : ι → Factor V) (q : V) (ht : 0 < t) (hf : Function.Odd f) :
    (∫ x, tilted R q t x * f x) = 0 := by
  rw [tilted_integral R q ht]
  suffices hh : (∫ x, density R q x * f (√t • x)) = 0 by rw [hh,mul_zero]
  have he := integral_neg_eq_self (μ := volume) (fun x => density R q x * f (√t • x))
  simp only [density_neg,smul_neg,hf _,mul_neg,integral_neg] at he
  linarith

theorem tilted_second (R : ι → Factor V) (q : V) (ht : 0 < t) (v w : V) :
    (∫ x, tilted R q t x * (⟪v,x⟫ * ⟪w,x⟫)) =
      t^(depth R q) * (t * moment2 R q (cross v (innerSL ℝ w))) := by
  rw [tilted_integral R q ht (fun x => ⟪v,x⟫ * ⟪w,x⟫),moment2_eq]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [cross_apply,innerSL_apply_apply,real_inner_smul_right]
  nth_rw 3 [← sq_sqrt ht.le]
  ring

theorem tilted_covariance (h : StarFlow R G) (q : V) (ht : 0 < t) (v w : V) :
    (∫ x, tilted R q t x * (⟪v,x⟫ * ⟪w,x⟫)) / (∫ x, tilted R q t x) =
      2*t * ⟪covariance R q v,w⟫ := by
  rw [tilted_second R q ht,tilted_mass R q ht,covariance_inner,covarianceRow_apply]
  have hp := μ0_pos h q
  have hb := rpow_pos_of_pos ht (depth R q)
  field_simp

end
end PolarHeat.Stratum
