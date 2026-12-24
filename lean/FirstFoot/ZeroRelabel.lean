/-
Changing the index origin multiplies the canonical product by one monomial.
-/
import FirstFoot.ZeroMode

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {X : ℤ → ℝ} {n : ℕ} {T : ℝ}

def relabel (X : ℤ → ℝ) (k i : ℤ) := X (i-k)

theorem relabel_row (hr : OrderedLift n T X) (k : ℤ) : OrderedLift n T (relabel X k) := by
  constructor
  · intro i j hij
    exact hr.strict (sub_lt_sub_right hij _)
  intro i
  rw [relabel,relabel,show i+n-k = i-k+n by omega,hr.shift]

theorem relabel_mean (hx : Tails X) (k : ℤ) (hu : Tails (relabel X k)) (x : ℝ) :
    (hu.law x).mean = (hx.law x).mean + k := by
  have hh := (Equiv.subRight k).hasSum_iff.mpr (mean_sum hx x)
  refine (mean_sum hu _).unique ((hh.add (Terminal.cutoff_sum k)).congr_fun fun j => ?_)
  simp only [tiltTerm,Terminal.cutoff,relabel,Function.comp_apply,Equiv.subRight_apply]
  split_ifs <;> first | omega | ring

theorem relabel_real (hx : Tails X) (k : ℤ) (hu : Tails (relabel X k)) (x : ℝ) :
    radial hu 0 x = exp (k*x)*radial hx 0 x := by
  let g (x : ℝ) := log (radial hu 0 x) - k*x - log (radial hx 0 x)
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    have he := ((log_deriv hu 0 x).sub ((hasDerivAt_id' x).const_mul (k:ℝ))).sub
      (log_deriv hx 0 x)
    rw [relabel_mean hx k hu,mul_one,add_sub_cancel_right,sub_self] at he
    exact he
  have hn := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) x 0
  simp only [g,radial_self,log_one,mul_zero,sub_zero] at hn
  rw [← exp_log (radial_pos hu 0 x),← exp_log (radial_pos hx 0 x),← exp_add]
  congr 1
  linarith

theorem relabel_canon (hx : Tails X) (k : ℤ) (hu : Tails (relabel X k)) (z : ℂ) :
    canon hu 0 z = Complex.exp (k*z)*canon hx 0 z := by
  have h : Differentiable ℂ (fun w => Complex.exp (k*w)*canon hx 0 w) :=
    (differentiable_const _ |>.mul differentiable_id).cexp.mul (canon_entire _ _)
  have he := real_identity (canon_entire hu 0) h (fun x => by
    simp only [canon_real,relabel_real hx k hu,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_intCast])
  exact congrFun he z

end ThetaRows

end
end HeatKernel.FirstFoot
