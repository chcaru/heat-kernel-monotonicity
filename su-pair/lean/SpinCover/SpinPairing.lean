/-
The nondegenerate Haar pairing on continuous functions.
-/
import SpinCover.SpinHaar

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory MeasureTheory.Measure

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem prod_int (f h : Space n) : Integrable (fun x => f x * h x) (haar n) :=
  integrable (f.continuous.fun_mul h.continuous)

def pairing : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f h => ∫ x, f x * h x ∂haar n)
    (by
      intro f h g
      simp only [ContinuousMap.add_apply,add_mul]
      rw [integral_add (prod_int f g) (prod_int h g)])
    (by
      intro c f g
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul])
    (by
      intro f h g
      simp only [ContinuousMap.add_apply,mul_add]
      rw [integral_add (prod_int f h) (prod_int f g)])
    (by
      intro c f g
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul])

theorem pairing_eq (f h : Space n) : pairing f h = ∫ x, f x * h x ∂haar n := rfl

theorem pair_symm (f h : Space n) : pairing h f = pairing f h := by
  exact integral_congr_ae (ae_of_all _ fun g => mul_comm (h g) (f g))

def energy (f : Space n) : ℝ := pairing f f

theorem energy_eq (f : Space n) : energy f = ∫ x, (f x)^2 ∂haar n := by
  simp only [energy,pairing_eq,pow_two]

theorem energy_nonneg (f : Space n) : 0 ≤ energy f := by
  rw [energy_eq]
  exact integral_nonneg fun _ => sq_nonneg _

theorem energy_pos (hf : f ≠ 0) : 0 < energy f := by
  obtain ⟨g,hg⟩ := Function.ne_iff.mp (show (⇑f) ≠ (⇑(0 : Space n)) from
    fun he => hf (ContinuousMap.ext (congrFun he)))
  rw [energy_eq]
  exact integral_pos_of_integrable_nonneg_nonzero (f.continuous.pow 2)
    (integrable (f.continuous.pow 2)) (fun _ => sq_nonneg _) (pow_ne_zero 2 hg)

theorem energy_zero (hf : energy f = 0) : f = 0 :=
  by_contra fun he => (energy_pos he).ne' hf

theorem energy_difference (f h : Space n) :
    energy (f-h) = energy f + energy h - 2 * pairing f h := by
  simp only [energy,map_sub,LinearMap.sub_apply,pair_symm f h]
  ring

theorem pair_bound (f h : Space n) : |pairing f h| ≤ ‖f‖ * ‖h‖ := by
  rw [pairing_eq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∀ x, ‖f x * h x‖ ≤ ‖f‖ * ‖h‖ := fun g =>
    (norm_mul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm g) (h.norm_coe_le_norm g)
      (norm_nonneg _) (norm_nonneg _))
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (prod_int f h).norm (integrable_const _) hb
end
end HeatKernel.Spin
