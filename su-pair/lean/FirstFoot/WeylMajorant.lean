/-
Absolute convergence remains valid after differentiating every
column by its full collision order. Reuse the absolute Fourier
mode bound from the Poisson proof, before averaging over permutations.
-/
import FirstFoot.WeylQuotient
import FirstFoot.WeylWeight

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def jetWeight (t : ℝ) (u : Vec n) (m : Fin n → ℤ) :=
  weight t m * ∏ j, jets u m j j

def jetFactor (n : ℕ) (t : ℝ) :=
  leading n * (factorials n:ℂ) * (exp (-t * rhoSq n):ℂ)

theorem jetFactor_ne (n : ℕ) (t : ℝ) : jetFactor n t ≠ 0 := by
  have hf := factorials_pos n
  have h : (2*π*Complex.I:ℂ) ≠ 0 := Turns.nonzero_period
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h))
    (Complex.ofReal_ne_zero.mpr hf.ne')) (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')

theorem jetWeight_mode (ht : 0 < t) (u : Vec n) (h : ℤ) (m : Fiber n h) :
    jetWeight t u m.val =
      (undo n t h:ℂ) * mode (π^2/t) u m.val / jetFactor n t := by
  apply (eq_div_iff (jetFactor_ne n t)).mpr
  have hf : (factorials n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factorials_pos n).ne'
  have hc := congrArg Complex.ofReal (cancel_exp t m.val)
  simp only [m.property,Complex.ofReal_mul] at hc
  rw [jetWeight,weight,dimension,mode_formula,product,reciprocal ht,jetFactor]
  field_simp
  ring_nf at hc ⊢
  grind

theorem jetWeight_sum (ht : 0 < t) (u : Vec n) (h : ℤ) :
    Summable (fun m : Fiber n h => jetWeight t u m.val) := by
  simp_rw [jetWeight_mode ht u h]
  exact ((mode_summable (by positivity : 0 < π^2/t) u h).mul_left _).div_const _

def majorant (t : ℝ) (u : Vec n) (m : Fin n → ℤ) :=
  ∑ p : Equiv.Perm (Fin n), ‖jetWeight t u (m ∘ p)‖

theorem majorant_sum (ht : 0 < t) (u : Vec n) (h : ℤ) :
    Summable (fun m : Fiber n h => majorant t u m.val) := by
  unfold majorant
  apply summable_sum
  intro p _
  have hs := (permute p h).summable_iff.mpr (jetWeight_sum ht u h).norm
  exact hs

theorem separated_bound (e t : ℝ) (u : Vec n) (m : Fin n → ℤ) :
    ‖weight t m * (separated e u m).det‖ ≤ majorant t u m := by
  rw [Matrix.det_apply',mul_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
  intro p _
  rw [jetWeight,weight_perm,← mul_assoc,mul_comm (weight t m),
    norm_mul,norm_mul ((↑(Equiv.Perm.sign p:ℤ):ℂ)*_),norm_prod,norm_prod]
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
  intro j _
  simp only [separated,jets,Matrix.of_apply,norm_mul,norm_pow,norm_osc,mul_one,
    Function.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (quotient_bound _ _) _

end
end HeatKernel.FirstFoot.Weyl
