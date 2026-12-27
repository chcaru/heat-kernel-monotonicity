/-
Product and quotient rules for derivatives proportional to the current value.
-/
import FirstFoot.RadialResolve

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {f g : ℝ → ℝ} {a b x : ℝ}

def Rate (f : ℝ → ℝ) (a x : ℝ) : Prop := HasDerivAt f (f x * a) x

theorem Rate.mul (hf : Rate f a x) (hg : Rate g b x) :
    Rate (fun u => f u * g u) (a+b) x := by
  unfold Rate at *
  apply (hf.fun_mul hg).congr_deriv
  ring

theorem Rate.div (hf : Rate f a x) (hg : Rate g b x) (hn : g x ≠ 0) :
    Rate (fun u => f u / g u) (a-b) x := by
  unfold Rate at *
  apply (hf.fun_div hg hn).congr_deriv
  field_simp

theorem Rate.pow (hf : Rate f a x) (n : ℕ) : Rate (fun u => f u ^ n) (n*a) x := by
  induction n with
  | zero =>
    simp only [Rate,pow_zero,Nat.cast_zero,zero_mul,one_mul]
    exact hasDerivAt_const _ _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    simpa only [pow_succ] using ih.mul hf

theorem Rate.congr (hf : Rate f a x) (he : a = b) : Rate f b x := he ▸ hf

theorem Rate.log (hf : Rate f a x) (hn : f x ≠ 0) :
    HasDerivAt (fun u => Real.log (f u)) a x := by
  unfold Rate at hf
  simpa only [mul_div_cancel_left₀ _ hn] using hf.log hn

theorem Rate.exp (hf : HasDerivAt f a x) : Rate (fun u => Real.exp (f u)) a x := hf.exp

theorem Rate.sin (hf : HasDerivAt f a x) (hn : Real.sin (f x) ≠ 0) :
    Rate (fun u => Real.sin (f u)) (cos (f x)*a / Real.sin (f x)) x := by
  apply hf.sin.congr_deriv
  field_simp

end Radial

end
end HeatKernel.FirstFoot
