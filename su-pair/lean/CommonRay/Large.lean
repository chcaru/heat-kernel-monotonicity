/-
Subtract the stationary density at long times. A uniform bound
on differences between arbitrary points bounds the centered
density itself by Haar normalization.
-/
import CommonRay.UniformVelocity

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {t : ℝ} {X : Mat n}

def fast (n : ℕ) (t : ℝ) := exp (-t * gap n)

theorem convert_scale {C x : ℝ} (hb : |factor n 1 t * x| ≤ C) :
    |x| ≤ C / factor n 1 0 * fast n t := by
  have he : factor n 1 t * fast n t = factor n 1 0 := by
    rw [factor,factor,fast,mul_right_comm,← exp_add]
    ring_nf
  rw [abs_mul,abs_of_pos (factor_pos _ _ _)] at hb
  apply le_of_mul_le_mul_left _ (factor_pos n 1 t)
  rw [mul_left_comm,he,div_mul_cancel₀ _ (factor_pos _ _ _).ne']
  exact hb

theorem density_decay (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → ∀ g : SU n, |density t g - 1| ≤ C * fast n t := by
  have hp : 0 < n := by omega
  obtain ⟨B,hb,he⟩ := compact_bound hp (f := groupValue hp 1) (group_cont hp zero_lt_one)
  refine ⟨(B+B)/factor n 1 0,div_nonneg (add_nonneg hb hb) (factor_pos _ _ _).le,?_⟩
  intro t ht g
  have hv (x : SU n) : |factor n 1 t * (density t g - density t x)| ≤ B+B := by
    have h₁ := group_difference hn zero_lt_one ht g
    have h₂ := group_difference hn zero_lt_one ht x
    have hh : factor n 1 t * (density t g - density t x) =
        groupValue hp 1 (index ht) g - groupValue hp 1 (index ht) x := by
      dsimp only at h₁ h₂
      linarith
    rw [hh]
    exact (abs_sub _ _).trans (add_le_add (he _ _) (he _ _))
  apply convert_scale
  have ha := zero_lt_one.trans_le ht
  have hh := norm_integral_le_of_norm_le_const (μ := haar hp)
    (f := fun x => factor n 1 t * (density t g - density t x)) (C := B+B)
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hv x))
  rw [integral_const_mul,integral_sub (integrable_const _) (haar_integrable hp (density_cont hp ha)),
    integral_const,haar_mass hp ha,probReal_univ,one_smul,mul_one,Real.norm_eq_abs] at hh
  exact hh

theorem velocity_decay (hn : 2 ≤ n) (hX : Tangent X) :
    let hp : 0 < n := by omega
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → ∀ g : SU n, |velocity hp X t g| ≤ C * fast n t := by
  have hp : 0 < n := by omega
  obtain ⟨B,hb,he⟩ := compact_bound hp (f := groupDiff hp X 1) (groupDiff_cont hp zero_lt_one X)
  refine ⟨B/factor n 1 0,div_nonneg hb (factor_pos _ _ _).le,?_⟩
  intro t ht g
  apply convert_scale
  rw [← groupDiff_eq hn zero_lt_one ht hX g]
  exact he _ _

end
end HeatKernel.FirstFoot.CommonRay
