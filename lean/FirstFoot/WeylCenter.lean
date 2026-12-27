/-
The scalar factor between the product of n one-dimensional Poisson
formulas and the single formula for the center of mass.
-/
import FirstFoot.WeylTheta
import FirstFoot.WeylExpansion
import Mathlib.Algebra.BigOperators.Intervals

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

def degree (n : ℕ) := n*(n-1)/2

theorem degree_sum (n : ℕ) : (∑ i, consecutive n i) = degree n := by
  rw [degree,← sum_range_id,← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j => j.val)]
  refine sum_congr rfl fun i _ => ?_
  simp [Fin.revPerm,consecutive]
  omega

def prefactor (n : ℕ) (T : ℝ) := (2*T)^(degree n) * (√(T/π))^n / √(n*T/π)

theorem scale_formula (hn : 0 < n) (ht : 0 < T) (v : ℝ) :
    DualHeat.scale n T v = prefactor n T * √(n*T/π) * exp (-(n*T)*v^2) := by
  have hp : √(n*T/π) ≠ 0 := by positivity
  rw [prefactor,div_mul_cancel₀ _ hp,DualHeat.scale,prod_mul_distrib,prod_pow_eq_pow_sum,
    degree_sum,prod_const,card_univ,Fintype.card_fin,DualHeat.weight,mul_pow (√(T/π)) (exp _) n,← exp_nat_mul]
  rw [← mul_assoc,show n*(-T*v^2) = -(n*T)*v^2 by ring]

theorem center (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) (v : ℝ) :
    (transformed T u v).det =
      (prefactor n T:ℂ) * ∑ j : Fin n, (residue T u j:ℂ) *
        DualHeat.dual 0 0 0 (j.val/(n:ℝ)) (n*T) v := by
  rw [transformed_det ht,scale_formula hn ht,← Complex.ofReal_mul]
  change ((prefactor n T * √(n*T/π) * exp (-(n*T)*v^2) * momentDet T u (2*T*v):ℝ):ℂ) = _
  rw [mul_assoc _ (exp _),theta_decomposition hn ht hu,
    Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,Complex.ofReal_sum,mul_sum]
  apply congrArg (fun z => (prefactor n T:ℂ) * z)
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul,mul_left_comm,theta_dual (show 0 < (n:ℝ)*T by positivity)]

end
end HeatKernel.FirstFoot.Weyl
