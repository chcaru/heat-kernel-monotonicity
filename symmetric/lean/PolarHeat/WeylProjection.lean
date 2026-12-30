/-
Weyl averaging is a uniform contraction and sends each exponential to its orbit average.
-/
import PolarHeat.PeriodicApproximation

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {F G : V → ℂ}

def project (R : ι → Factor V) [Fintype (group R)] : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun F x := sizeInv R • ∑ k : group R, F (k.val.symm x)
  map_add' := by
    intro F G
    funext x
    simp only [Pi.add_apply,sum_add_distrib,smul_add]
  map_smul' := by
    intro c F
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,← Finset.smul_sum]
    exact smul_comm _ _ _

lemma project_apply (R : ι → Factor V) [Fintype (group R)] (F : V → ℂ) (x : V) :
    project R F x = sizeInv R • ∑ k : group R, F (k.val.symm x) := rfl

lemma project_fixed (h : ∀ k : group R, ∀ x, F (k.val x) = F x) : project R F = F := by
  funext x
  have hh (k : group R) : F (k.val.symm x) = F x := h k⁻¹ x
  simp only [project_apply,hh,sum_const,card_univ,sizeInv]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]

lemma project_bound (h : ∀ x, ‖F x‖ ≤ t) (x : V) : ‖project R F x‖ ≤ t := by
  rw [project_apply,norm_smul,Real.norm_of_nonneg sizeInv_pos.le]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) sizeInv_pos.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) sizeInv_pos.le) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sizeInv,inv_mul_cancel_left₀ (by positivity)]

lemma project_exp (v : V) : project R (exponential v) = series (average R v) := by
  funext x
  rw [project_apply]
  have he (k : group R) : exponential v (k.val.symm x) = exponential (k.val v) x := by
    rw [exponential,exponential,k.val.inner_map_eq_flip]
  simp_rw [he]
  apply Complex.ext
  · simp only [Complex.smul_re,smul_eq_mul,Complex.re_sum,exp_re]
    rfl
  simp only [Complex.smul_im,smul_eq_mul,Complex.im_sum,exp_im]
  rfl

end
end PolarHeat.Harmonic
