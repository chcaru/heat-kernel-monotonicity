/-
The inverse Gaussian and its spatial derivatives, including the mixed term.
-/
import PolarHeat.PlaneExpansion

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

def reversePulse (d t : ℝ) (x : D) := t^d * exp (t⁻¹ * heatPhase x)

theorem reversePulse_pos (d : ℝ) (ht : 0 < t) (x : D) :
    0 < reversePulse d t x := mul_pos (rpow_pos_of_pos ht _) (exp_pos _)

lemma reversePulse_mul (d : ℝ) (ht : 0 < t) (x : D) :
    pulse d t x * reversePulse d t x = 1 := by
  rw [pulse,reversePulse,mul_mul_mul_comm,← exp_add,neg_div,one_div,neg_mul,neg_add_cancel,
    exp_zero,mul_one,← rpow_add ht,neg_add_cancel,rpow_zero]

lemma reversePulse_smooth (d t : ℝ) : ContDiff ℝ ∞ (reversePulse d t : D → ℝ) :=
  contDiff_const.mul (contDiff_const.mul heatPhase_smooth).exp

lemma reversePulse_first (d t : ℝ) (x v : D) :
    fderiv ℝ (reversePulse d t) x v = reversePulse d t x / t * (⟪x,v⟫/2) := by
  have ha := heatPhase_smooth.differentiable (by simp) x
  unfold reversePulse
  rw [fderiv_const_mul (ha.const_mul t⁻¹).exp, first_exp (ha.const_mul t⁻¹),
    fderiv_const_mul ha,heatPhase_first]
  simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

lemma reversePulse_mixed (d t : ℝ) (x u v : D) :
    second (reversePulse d t) x u v = reversePulse d t x / t * (⟪u,v⟫/2) +
      reversePulse d t x / t^2 * (⟪x,u⟫/2) * (⟪x,v⟫/2) := by
  have hh := (reversePulse_smooth (D := D) d t).of_le (by decide : (2:WithTop ℕ∞) ≤ ∞)
  have hf := fixed_second hh x u v
  have hg := ((fixed_line (hh.differentiable (by norm_num) x) u).div_const t).mul
    ((Gaussian.inner_line x u v 0).div_const 2)
  simp only [reversePulse_first] at hf hg
  rw [hf.unique hg]
  simp only [zero_smul,add_zero]
  ring
end
end PolarHeat.Riemann
