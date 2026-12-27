/-
Second derivatives on matrix curves. Two curves with the same
position and velocity have the same ambient Hessian term.
-/
import FirstFoot.TorusIdentification

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def secondOn (F : E → ℂ) (a : ℝ → E) := iteratedDeriv 2 (fun s => F (a s)) 0

def acceleration (F : E → ℂ) (M V A : E) :=
  fderiv ℝ (fderiv ℝ F) M V V + fderiv ℝ F M A

theorem secondOn_eq {F : E → ℂ} {A : E} (hf : ContDiff ℝ 2 F) {a v : ℝ → E}
    (hd : ∀ r, HasDerivAt a (v r) r) (ha : HasDerivAt v A 0) :
    secondOn F a = acceleration F (a 0) (v 0) A := by
  have hc : Differentiable ℝ F := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ F) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have he : deriv (fun r => F (a r)) = fun r => fderiv ℝ F (a r) (v r) :=
    funext fun r => ((hc (a r)).hasFDerivAt.comp_hasDerivAt r (hd r)).deriv
  have hu := ((h2 (a 0)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)).clm_apply ha
  rw [secondOn,iteratedDeriv_succ,iteratedDeriv_one,he]
  exact hu.deriv

def trajectory (M X : Mat n) (r : ℝ) := M * NormedSpace.exp (r • X)

def square (F : Mat n → ℂ) (M X : Mat n) := secondOn F (trajectory M X)

theorem trajectory_zero (M X : Mat n) : trajectory M X 0 = M := by
  simp [trajectory]

theorem trajectory_deriv (M X : Mat n) (r : ℝ) :
    HasDerivAt (trajectory M X) (trajectory M X r * X) r := by
  rw [trajectory,mul_assoc]
  exact (hasDerivAt_exp_smul_const X r).const_mul M

theorem square_eq {F : Mat n → ℂ} (hf : ContDiff ℝ 2 F) (M X : Mat n) :
    square F M X = acceleration F M (M*X) (M*X*X) := by
  rw [square,secondOn_eq hf (v := fun r => trajectory M X r * X)
    (trajectory_deriv M X) ((trajectory_deriv M X 0).mul_const X),trajectory_zero]

end
end HeatKernel.FirstFoot.Geometric
