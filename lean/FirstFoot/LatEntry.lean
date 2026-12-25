/-
Each entry is an ordinary turn derivative of a polynomial times the Gaussian.
-/
import FirstFoot.LatExpand

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

def entry (t b : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => b^k * exp (-t*b^2)
  | r+1 => lowering t (entry t b r)

theorem entry_deriv (t b : ℝ) (r k : ℕ) :
    HasDerivAt (fun u => entry t u r k) (entry t b (r+1) k) b := by
  induction r generalizing k with
  | zero =>
    have he : (fun u => entry t u 0 k) = fun u => Gaussian.atom 0 k 0 u t 0 := by
      funext u
      simp [entry,Gaussian.atom,wave]
    rw [he]
    apply (atom_turn 0 k 0 b t 0).congr_deriv
    simp [Gaussian.atom,wave,entry,lowering,act]
  | succ r ih =>
    have hd := ((ih (k-1)).const_mul (k:ℝ)).fun_sub ((ih (k+1)).const_mul (2*t))
    simpa only [entry,lowering,LinearMap.coe_mk,AddHom.coe_mk,act,zero_mul,add_zero] using hd

theorem entry_eq (t : ℝ) (r k : ℕ) :
    iteratedDeriv r (fun b => b^k * exp (-t*b^2)) = fun b => entry t b r k := by
  induction r with
  | zero => exact iteratedDeriv_zero
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun b => (entry_deriv t b r k).deriv

end Lattice

end
end HeatKernel.FirstFoot
