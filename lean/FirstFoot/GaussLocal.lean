/-
Compact control of the coefficient derivatives and their first moments.
-/
import FirstFoot.GaussCenter

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {f g : Curve} {S : Set ℝ}

def LocalBound (S : Set ℝ) (f : Curve) := ∀ x : ℝ, ∃ u : Coeff, Summable u ∧
  ∀ j h, h ∈ S → ‖atRadius x (f h) j‖ ≤ u j ∧ ‖D (atRadius x (f h)) j‖ ≤ u j

theorem estimate_D (a : Coeff) (x : ℝ) (j : ℤ) :
    ‖D (atRadius x a) j‖ ≤ ‖stretch (x-1) a j‖ + ‖stretch (x+1) a j‖ := by
  simp only [D,atRadius,twist,stretch,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_pos (exp_pos _)]
  rw [mul_sub,mul_add,mul_one,sub_eq_add_neg,exp_add,exp_add,← add_mul,← mul_add,← mul_assoc,
    mul_comm |(j:ℝ)| (exp _)]
  have he : |(j:ℝ)| ≤ exp (-(j:ℝ)) + exp j := by
    rw [abs_le]
    constructor <;> linarith [add_one_le_exp (j:ℝ),add_one_le_exp (-(j:ℝ)),
      exp_pos (j:ℝ),exp_pos (-(j:ℝ))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (exp_pos _).le) (abs_nonneg _)

theorem Tame.localBound (h : Tame f) (y : ℝ) (hs : ∀ v ∈ S, |v| ≤ 1) :
    LocalBound S (fun v => f (y+v)) := by
  intro x
  let R := |y|+1
  obtain ⟨u,hu,he⟩ := h R x
  obtain ⟨l,hl,ha⟩ := h R (x-1)
  obtain ⟨r,hr,hb⟩ := h R (x+1)
  refine ⟨_,hu.add (hl.add hr),fun j v hv => ?_⟩
  have hy : |y+v| ≤ R := (abs_add_le _ _).trans (add_le_add le_rfl (hs v hv))
  have hh : ‖atRadius x (f (y+v)) j‖ ≤ u j := by
    simpa [atRadius,twist] using he j _ hy
  have hd := (estimate_D (f (y+v)) x j).trans (add_le_add (ha j _ hy) (hb j _ hy))
  exact ⟨hh.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hd)),
    hd.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hh))⟩

theorem bound_smul (x a : ℝ) (f : Coeff) :
    atRadius x (a • f) = a • atRadius x f := by rw [atRadius,atRadius,stretch_smul,twist_scalar]

theorem LocalBound.scale (h : LocalBound S f) {a : ℝ → ℝ} {C : ℝ}
    (ha : ∀ v ∈ S, ‖a v‖ ≤ C) : LocalBound S (fun v => a v • f v) := by
  intro x
  obtain ⟨u,hu,he⟩ := h x
  refine ⟨_,hu.mul_left C,fun j v hv => ?_⟩
  have hh := ha v hv
  have H {r : ℝ} (hr : ‖r‖ ≤ u j) : ‖a v • r‖ ≤ C * u j := by
    rw [norm_smul]
    exact mul_le_mul hh hr (norm_nonneg _) ((norm_nonneg _).trans hh)
  simp only [bound_smul,D_scale,Pi.smul_apply]
  exact ⟨H (he j v hv).1,H (he j v hv).2⟩

theorem LocalBound.add (h : LocalBound S f) (k : LocalBound S g) :
    LocalBound S (fun v => f v+g v) := by
  intro x
  obtain ⟨u,hu,he⟩ := h x
  obtain ⟨l,hl,ha⟩ := k x
  refine ⟨_,hu.add hl,fun j v hv => ?_⟩
  have hg := he j v hv
  have hh := ha j v hv
  simp only [D,atRadius,twist,stretch,Pi.add_apply,mul_add]
  exact ⟨(norm_add_le _ _).trans (add_le_add hg.1 hh.1),
    (norm_add_le _ _).trans (add_le_add hg.2 hh.2)⟩

end Gaussian

end
end HeatKernel.FirstFoot
