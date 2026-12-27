/-
Exponential tilts of the real trace pairing. Compute the first
and second derivatives directly on the translated one-parameter
subgroups, and record the ambient regularity for integration by parts.
-/
import MatrixHeat.Trace

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

def functional (A : Mat n) : Mat n →L[ℝ] ℝ :=
  Complex.reCLM.comp (((Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap).comp
    (ContinuousLinearMap.mul ℝ (Mat n) A))

def tilt (A M : Mat n) := exp (proj A M - proj A 1)

def tiltTest (A : Mat n) (g : SU n) := tilt A g.val

theorem tilt_regular (A : Mat n) : Regular (tiltTest A) := by
  have hs : ContDiff ℝ 2 (tilt A) :=
    Real.contDiff_exp.comp ((functional A).contDiff.sub contDiff_const)
  exact ⟨_,Complex.ofRealCLM.contDiff.comp hs,fun _ => rfl⟩

theorem tilt_pos (A : Mat n) (g : SU n) : 0 < tiltTest A g := exp_pos _

theorem tilt_one (A : Mat n) : tiltTest A 1 = 1 := by
  change exp (proj A 1 - proj A 1) = _
  rw [sub_self,exp_zero]

theorem project_deriv (A : Mat n) {f : ℝ → Mat n} {V : Mat n} (h : HasDerivAt f V t) :
    HasDerivAt (fun r => proj A (f r)) (proj A V) t :=
  (functional A).hasFDerivAt.comp_hasDerivAt t h

theorem tilt_deriv (A M X : Mat n) (s : ℝ) :
    HasDerivAt (fun r => tilt A (trajectory M X r))
      (tilt A (trajectory M X s) * proj A (trajectory M X s * X)) s :=
  ((project_deriv A (trajectory_deriv M X s)).sub_const (proj A 1)).exp

theorem tilt_square (A M X : Mat n) :
    (square (fun N => (tilt A N:ℂ)) M X).re =
      tilt A M * ((proj A (M*X))^2 + proj A (M*(X*X))) := by
  have hd := (tilt_deriv A M X 0).fun_mul (project_deriv A ((trajectory_deriv M X 0).mul_const X))
  have he : deriv (fun r => (tilt A (trajectory M X r):ℂ)) =
      fun r => ((tilt A (trajectory M X r) * proj A (trajectory M X r * X):ℝ):ℂ) :=
    funext fun r => (tilt_deriv A M X r).ofReal_comp.deriv
  rw [square,secondOn,iteratedDeriv_succ,iteratedDeriv_one,he,hd.ofReal_comp.deriv,
    Complex.ofReal_re,trajectory_zero,mul_assoc M]
  ring

end
end HeatKernel.FirstFoot.MatrixHeat
