/-
The uncentered Gaussian sum over all integer lifts with the prescribed signs.
-/
import FirstFoot.LatEntry

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {r : Orders n} {u : Vec n}

def weight (σ : ℕ) (b x : ℝ) (j : ℤ) := wave σ j * exp ((j+b)*x)

theorem entry_sum (σ r k : ℕ) (ht : 0 < t) (b x : ℝ) :
    HasSum (fun j : ℤ => weight σ b x j * entry t (j+b) r k)
      (pureColumn σ b t x r k) := by
  induction r generalizing k with
  | zero =>
    refine (atom_sum σ k b x ht).hasSum.congr_fun ?_
    intro j
    rw [weight,entry,Gaussian.atom,exp_add]
    ring
  | succ r ih =>
    have hh := ((ih (k-1)).mul_left (k:ℝ)).sub ((ih (k+1)).mul_left (2*t))
    simp only [pureColumn,lowering,LinearMap.coe_mk,AddHom.coe_mk,act,zero_mul,add_zero]
    apply hh.congr_fun
    intro j
    simp [entry,lowering,act]
    ring

def lifted (r : Orders n) (t : ℝ) (u : Vec n) (v : Fin n → ℤ) :=
  (Matrix.of fun i j => entry t (v j+u j) (r j) (consecutive n i)).det

theorem lifted_sum (σ : ℕ) (hc : Complete r u) (ht : 0 < t) (x : ℝ) :
    HasSum (fun v : Fin n → ℤ => (∏ i, weight σ (u i) x (v i)) * lifted r t u v)
      (moments σ r u t x).det := by
  rw [strip σ hc]
  refine (expand (A := stripped σ r u t x)
    (a := fun i j k => weight σ (u j) x k * entry t (k+u j) (r j) (consecutive n i))
    (fun i j => entry_sum σ (r j) (consecutive n i) ht (u j) x)).congr_fun ?_
  intro v
  exact (Matrix.det_mul_row (fun i => weight σ (u i) x (v i))
    (Matrix.of fun i j => entry t (v j+u j) (r j) (consecutive n i))).symm

end Lattice

end
end HeatKernel.FirstFoot
