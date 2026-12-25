/-
A translated Gaussian column differs by a common triangular change of moments.
-/
import FirstFoot.LatCenter

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

def source (σ r : ℕ) (u t a x : ℝ) := column σ u t (x+a) r 0

theorem iter (σ r k : ℕ) (ht : 0 < t) (u a : ℝ) :
    iteratedDeriv k (source σ r u t a) = fun x => column σ u t (x+a) r k := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have hd := (shift_space σ u ht (x+a) r k).comp x ((hasDerivAt_id' x).add_const a)
    rw [mul_one] at hd
    exact hd.deriv

theorem smooth (σ r k : ℕ) (ht : 0 < t) (u a : ℝ) :
    ContDiff ℝ k (source σ r u t a) := by
  have hd (i : ℕ) : Differentiable ℝ (iteratedDeriv i (source σ r u t a)) := by
    rw [iter σ r i ht]
    intro x
    exact ((shift_space σ u ht (x+a) r i).comp x
      ((hasDerivAt_id' x).add_const a)).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun i _ => (hd i).continuous,fun i _ => hd i⟩

def change (t b x : ℝ) (k i : ℕ) : ℝ :=
  k.choose i * iteratedDeriv (k-i) (scale t b) x

theorem shifted_column (σ r k : ℕ) (w : ℤ) (ht : 0 < t) (b x u : ℝ) :
    column σ (u+b-w) t (x+2*t*b) r k =
      wave σ w * ∑ i ∈ range (k+1), change t b x k i * column σ u t x r i := by
  have he : source σ r (u+b-w) t (2*t*b) =
      fun z => wave σ w * (source σ r u t 0 z * scale t b z) := by
    funext z
    rw [source,source,add_zero,column_change σ w ht]
    ring
  have hc : ContDiff ℝ k (scale t b) := by unfold scale; fun_prop
  change (fun z => column σ (u+b-w) t (z+2*t*b) r k) x = _
  rw [← iter σ r k ht,he,iteratedDeriv_const_mul]
  rw [iteratedDeriv_fun_mul (smooth σ r k ht u 0).contDiffAt hc.contDiffAt]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [iter σ r i ht,add_zero]
  unfold change
  ring
  exact ((smooth σ r k ht u 0).mul hc).contDiffAt

end Lattice

end
end HeatKernel.FirstFoot
