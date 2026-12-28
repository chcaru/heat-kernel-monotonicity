/-
The variance as a derivative of the log partition function.
-/
import ClassicalGroups.Toda

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {f : ℝ → ℝ}

theorem second_log (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (z : ℝ) :
    deriv (deriv (fun x => log (f x))) z = deriv (deriv f) z / f z - (deriv f z / f z)^2 := by
  have h x := ((hf.differentiable (by simp)) x).hasDerivAt
  rw [show deriv (fun x => log (f x)) = fun x => deriv f x / f x from funext fun x =>
    ((h x).log (hp x).ne').deriv]
  refine ((((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) z).hasDerivAt.div
    (h z) (hp z).ne').deriv.trans ?_
  have := hp z
  field_simp

theorem radius (ht : 0 < t) (n : ℕ) (s : ℝ) :
    R n t s = deriv (deriv (fun z => log (hankel n t z))) (tilt n t s) :=
  (second_log (smooth n ht) (hankel_pos n ht) _).symm

theorem tilt_deriv (t : ℝ) (n : ℕ) (s : ℝ) : HasDerivAt (tilt n t) (-2*t) s := by
  exact (((hasDerivAt_id' s).sub_const (((n:ℝ)-1)/2)).const_mul (-2*t)).congr_deriv (mul_one _)

theorem L_first (ht : 0 < t) (n : ℕ) :
    deriv (L n t) = fun s => -2*t*n*y n s +
      deriv (fun z => log (hankel n t z)) (tilt n t s) * (-2*t) := by
  have hh := ((smooth n ht).log (fun x => (hankel_pos _ ht x).ne')).differentiable (by simp)
  have he : L n t = fun s => -t*n*(y n s)^2 + log (hankel n t (tilt n t s)) := by
    ext s;rw [L,H,log_mul (exp_pos _).ne' (hankel_pos _ ht _).ne',log_exp]
  rw [he]
  ext s
  have hy : HasDerivAt (y n) 1 s := (hasDerivAt_id' s).sub_const _
  refine (((hy.pow 2).const_mul (-t*n)).fun_add
    ((hh (tilt n t s)).hasDerivAt.comp s (tilt_deriv t n s))).deriv.trans ?_
  norm_num;ring

theorem L_second (ht : 0 < t) (n : ℕ) :
    deriv (deriv (L n t)) = fun s => 4*t^2*R n t s - 2*n*t := by
  have hh := (contDiff_infty_iff_deriv.mp ((smooth n ht).log
    (fun x => (hankel_pos _ ht x).ne'))).2.differentiable (by simp)
  rw [L_first ht]
  ext s
  have hy : HasDerivAt (y n) 1 s := (hasDerivAt_id' s).sub_const _
  rw [radius ht]
  refine ((hy.const_mul (-2*t*n)).fun_add
    (((hh (tilt n t s)).hasDerivAt.comp s (tilt_deriv t n s)).mul_const (-2*t))).deriv.trans ?_
  ring
end
end HeatKernel.FirstFoot.Ensemble
