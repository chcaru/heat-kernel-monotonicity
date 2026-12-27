/-
The denominator is stationary at the foot and its acceleration
is finite and independent of time.
-/
import FootCurvature.Remove

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {a b c e z w y : ℝ} {f g : ℝ → ℝ}

theorem sinc_expansion : Quadratic sinc 0 (-(1/3)) := by
  have hc := Three.zero Real.hasDerivAt_cos (Real.hasDerivAt_sin 0).neg
  norm_num at hc
  have hs := Three.raise Real.hasDerivAt_sin Real.sin_zero hc
  have hh := hs.remove
  rw [sine_remove] at hh
  norm_num at hh
  exact hh

theorem sin_linear (a b : ℝ) :
    ∃ u v, Quadratic (fun h => sin (a + b*h)) u v := by
  have hd (x : ℝ) := ((hasDerivAt_id' x).const_mul b).const_add a
  exact ⟨_,_,Quadratic.of_deriv (fun x => (hd x).sin)
    ((hd 0).cos.mul_const _)⟩

theorem denominator_expansion (d : ℕ) (hy : 0 < y) (hu : y < 1)
    (hp : displacement d y = 0) :
    ∃ u, Quadratic (denominator d y) 0 u := by
  obtain ⟨_,_,hh⟩ := (sinc_expansion.arg_mul π pi_pos.ne').pow d
  obtain ⟨_,_,hi⟩ := sin_linear (π*y) (π*y)
  obtain ⟨_,_,hl⟩ := hi.pow d
  obtain ⟨_,_,hk⟩ := sin_linear (π*y) (π*(y-1))
  have he : denominator d y = fun x =>
      sinc (π*x)^d * sin (π*y + π*y*x)^d * sin (π*y + π*(y-1)*x) := by
    funext x
    rw [denominator,show π*((1+x)*y) = π*y+π*y*x by ring,
      show π*((1+x)*y-x) = π*y+π*(y-1)*x by ring]
  have ha := (hh.mul hl).mul hk
  rw [← he] at ha
  have hm : HasDerivAt (denominator d y) 0 0 := by
    simpa only [Rate,hp,zero_mul,mul_zero] using denominator_rate d hy hu
  rw [ha.first.unique hm] at ha
  exact ⟨_,ha⟩

end
end HeatKernel.FirstFoot.FootCurvature
