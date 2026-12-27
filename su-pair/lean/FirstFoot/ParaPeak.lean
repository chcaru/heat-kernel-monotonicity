/-
A spatial maximum gives the logarithmic slope and a one-sided second derivative.
-/
import FirstFoot.ParaDeriv

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} {t v K : ℝ} {f : Heat n}

theorem square_deriv {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a t) :
    HasDerivAt (fun y => g y ^ 2) (2*g t*a) t := by
  simpa using hd.fun_pow 2

theorem square_peak {g d : ℝ → ℝ} {a : ℝ} (h : IsLocalMax (fun x => g x ^ 2) v)
    (hn : g v ≠ 0) (hd : ∀ x, HasDerivAt g (d x) x) (ha : HasDerivAt d a v) :
    d v = 0 ∧ g v*a ≤ 0 := by
  have hh := curvature h (fun x => square_deriv (hd x)) (((hd v).const_mul 2).fun_mul ha)
  have hz := (mul_eq_zero.mp hh.1).resolve_left (mul_ne_zero two_ne_zero hn)
  have he := hh.2
  rw [hz] at he
  exact ⟨hz,by linarith⟩

theorem critical (ht : 0 < t) (hn : gauge f K t v ≠ 0)
    (h : IsLocalMax (fun x => gauge f K t x ^ 2) v) :
    f.eval t (t*v) ≠ 0 ∧ f.slope t (t*v) = n*v/2*f.eval t (t*v) ∧
      f.eval t (t*v) * (t*((f.wr.P t (t*v)).c - n*v/2*f.slope t (t*v))
        - n/2*f.eval t (t*v)) ≤ 0 := by
  have hh := square_peak h hn (space_deriv f ht K)
    (((weight_deriv n K t v).const_mul t).fun_mul (drift_deriv f ht v))
  have he := (mul_eq_zero.mp hh.1).resolve_left (by positivity)
  have hu := hh.2
  rw [he,mul_zero,zero_add,gauge] at hu
  refine ⟨right_ne_zero_of_mul hn,sub_eq_zero.mp he,?_⟩
  apply nonpos_of_mul_nonpos_right _ (show 0 < t*exp (t*rate n K v)^2 by positivity)
  convert hu using 1 <;> first | rfl | ring

end Parabolic

end
end HeatKernel.FirstFoot
