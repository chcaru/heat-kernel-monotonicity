/-
Summable bounds for coefficient functions, locally uniform in the turn.
-/
import FirstFoot.GaussTrace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

abbrev Coeff := ℤ → ℝ
abbrev Curve := ℝ → Coeff

def Tame (f : Curve) := ∀ (R x : ℝ), ∃ u : Coeff, Summable u ∧
  ∀ (j : ℤ) (y : ℝ), |y| ≤ R → ‖stretch x (f y) j‖ ≤ u j

variable {f g : Curve}

theorem Tame.rapid (h : Tame f) (y : ℝ) : Rapid (f y) := by
  intro x
  obtain ⟨u,hu,he⟩ := h |y| x
  exact Summable.of_norm_bounded hu fun j => he j y le_rfl

theorem Tame.summable (h : Tame f) (y : ℝ) : Summable (f y) :=
  Wronskians.summable (h.rapid y)

theorem Tame.uniform (h : Tame f) (R : ℝ) :
    ∃ u : Coeff, Summable u ∧ ∀ j y, |y| ≤ R → ‖f y j‖ ≤ u j := by
  obtain ⟨u,hu,he⟩ := h R 0
  exact ⟨u,hu,fun j y hy => by simpa [stretch] using he j y hy⟩

theorem Tame.const {a : Coeff} (h : Rapid a) : Tame (fun _ => a) :=
  fun _ x => ⟨_,(h x).norm,fun _ _ _ => le_rfl⟩

theorem Tame.add (h : Tame f) (k : Tame g) : Tame (fun y => f y + g y) := by
  intro R x
  obtain ⟨u,hu,he⟩ := h R x
  obtain ⟨v,hv,ha⟩ := k R x
  refine ⟨_,hu.add hv,fun j y hy => ?_⟩
  simp only [stretch,Pi.add_apply,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (he j y hy) (ha j y hy))

theorem Tame.scale (h : Tame f) (a : ℝ) : Tame (fun y => a • f y) := by
  intro R x
  obtain ⟨u,hu,he⟩ := h R x
  refine ⟨_,hu.mul_left ‖a‖,fun j y hy => ?_⟩
  rw [stretch_smul,Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (he j y hy) (norm_nonneg _)

theorem Tame.product (h : Tame f) (k : Tame g) : Tame (fun y => conv (f y) (g y)) := by
  intro R x
  obtain ⟨u,hu,he⟩ := h R x
  obtain ⟨v,hv,ha⟩ := k R x
  refine ⟨_,conv_summable hu hv,fun j y hy => ?_⟩
  rw [stretch_conv,conv,conv]
  have hs := (conv_sum (h.rapid y x) (k.rapid y x) j).summable.norm
  refine (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun i => ?_) (conv_sum hu hv j).summable)
  rw [norm_mul]
  exact mul_le_mul (he _ y hy) (ha _ y hy) (norm_nonneg _) ((norm_nonneg _).trans (he i y hy))

end Gaussian

end
end HeatKernel.FirstFoot
