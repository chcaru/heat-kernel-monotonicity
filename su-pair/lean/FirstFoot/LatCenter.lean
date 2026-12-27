/-
Shifting the mean coordinate and changing a lift by an integer.
-/
import FirstFoot.LatSign

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

def scale (t b x : ℝ) := exp (t*b^2+b*x)

theorem atom_change (σ : ℕ) (j w : ℤ) (t b x u : ℝ) :
    Gaussian.atom σ 0 (j+w) (u+b-w) t (x+2*t*b) =
      (wave σ w * scale t b x) * Gaussian.atom σ 0 j u t x := by
  rw [Gaussian.atom,Gaussian.atom,wave_plus,Int.cast_add,scale]
  rw [show -t*(j+(w:ℝ)+(u+b-w))^2+(j+(w:ℝ)+(u+b-w))*(x+2*t*b) =
    t*b^2+b*x+(-t*(j+u)^2+(j+u)*x) by ring,exp_add]
  ring

theorem scalar_change (σ : ℕ) (w : ℤ) (t b x u : ℝ) :
    moment σ 0 (u+b-w) t (x+2*t*b) =
      (wave σ w * scale t b x) * moment σ 0 u t x := by
  rw [moment,moment,← (Equiv.addRight w).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun j => atom_change σ j w t b x u

theorem column_change (σ : ℕ) (w : ℤ) (ht : 0 < t) (b x u : ℝ) (r : ℕ) :
    column σ (u+b-w) t (x+2*t*b) r 0 =
      (wave σ w * scale t b x) * column σ u t x r 0 := by
  induction r generalizing u with
  | zero => exact scalar_change σ w t b x u
  | succ r ih =>
    have hl := (column_turn σ 0 ht (u+b-w) (x+2*t*b) r).comp u
      (((hasDerivAt_id' u).add_const b).sub_const (w:ℝ))
    have hr := (column_turn σ 0 ht u x r).const_mul (wave σ w * scale t b x)
    rw [mul_one] at hl
    exact hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall ih))

end Lattice

end
end HeatKernel.FirstFoot
