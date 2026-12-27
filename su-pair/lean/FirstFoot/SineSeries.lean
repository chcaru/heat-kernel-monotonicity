/-
Pairing an absolutely convergent sine series against an integrable
function. For an odd sequence the projection recovers the coefficient
at each integer, including zero, with the same factor π.
-/
import FirstFoot.Orthogonal
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Finset Real Filter MeasureTheory
open scoped Topology Interval

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sine

def series (f : ℤ → ℝ) (θ : ℝ) := ∑' j, f j * wave j θ

variable {f : ℤ → ℝ} {g : ℝ → ℝ}

theorem wave_le (j : ℤ) (θ : ℝ) : |wave j θ| ≤ 1 := abs_sin_le_one _

theorem majorant (f : ℤ → ℝ) (j : ℤ) (θ : ℝ) :
    ‖f j*wave j θ‖ ≤ |f j| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (wave_le j θ)

theorem sum_cont (hf : Summable f) : Continuous (series f) := by
  apply continuous_tsum (f := fun j θ => f j * wave j θ) _ hf.abs (majorant f)
  intro j
  unfold wave
  fun_prop

theorem sum_eval (hf : Summable f) (θ : ℝ) :
    HasSum (fun j => f j * wave j θ) (series f θ) :=
  (Summable.of_norm_bounded hf.abs (fun j => majorant f j θ)).hasSum

theorem against (hf : Summable f) (hg : Continuous g) :
    HasSum (fun j => f j * integrate (fun θ => wave j θ * g θ))
      (integrate (fun θ => series f θ * g θ)) := by
  let μ := volume.restrict (Set.Ioo 0 π)
  let F := fun (j : ℤ) (θ : ℝ) => f j * (wave j θ * g θ)
  have hi (j : ℤ) : Integrable (F j) μ := by
    have hc : Continuous (F j) := by unfold F wave; fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hgi : Integrable g μ := hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hs : Summable (fun j => ∫ θ, ‖F j θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hf.abs.mul_right (∫ θ, ‖g θ‖ ∂μ))
    intro j
    rw [← integral_const_mul]
    apply integral_mono (hi j).norm (hgi.norm.const_mul _)
    intro θ
    simp only [F,← mul_assoc,norm_mul]
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right (majorant f j θ) (norm_nonneg (g θ))
  have hx : (fun θ => ∑' j, F j θ) = fun θ => series f θ * g θ := by
    funext θ
    refine HasSum.tsum_eq (((sum_eval hf θ).mul_right (g θ)).congr_fun fun j => ?_)
    unfold F
    rw [mul_assoc]
  have he := hasSum_integral_of_summable_integral_norm hi hs
  rw [hx] at he
  exact he.congr_fun fun j => (integral_const_mul _ _).symm

theorem project (hf : Summable f) (ho : ∀ i, f (-i) = -f i) (j : ℤ) :
    integrate (fun θ => wave j θ * series f θ) = π * f j := by
  have hc : Continuous (wave j) := by unfold wave; fun_prop
  have h := against hf hc
  rw [show (fun θ => wave j θ * series f θ) =
      (fun θ => series f θ * wave j θ) from funext fun θ => mul_comm _ _]
  have hs := ((hasSum_ite_eq j (f j)).sub (hasSum_ite_eq (-j) (f (-j)))).mul_left (π/2)
  rw [show π/2*(f j-f (-j)) = π*f j by rw [ho]; ring] at hs
  refine h.unique (hs.congr_fun fun i => ?_)
  rw [orth]
  have shift (a : ℤ) : (if i = a then f a else 0) = if i = a then f i else 0 := by
    split
    next h => rw [h]
    rfl
  rw [shift j,shift (-j)]
  split_ifs <;> ring

end Sine

end
end HeatKernel.FirstFoot
