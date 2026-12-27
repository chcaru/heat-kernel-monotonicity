/-
A general center-of-mass identity for Gaussian moment determinants of any multiplicities.
-/
import FirstFoot.LatTriangle

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ}

def moments (σ : ℕ) (r : Orders n) (u : Vec n) (t x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => column σ (u j) t x (r j) (consecutive n i)

def recenter (v : Vec n) (w : Fin n → ℤ) (b : ℝ) : Vec n :=
  fun i => v i+b-w i

theorem translated (σ : ℕ) (r : Orders n) (u : Vec n) (w : Fin n → ℤ)
    (ht : 0 < t) (b x : ℝ) :
    (moments σ r (recenter u w b) t (x+2*t*b)).det =
      wave σ (∑ i, w i) * scale t b x ^ n * (moments σ r u t x).det := by
  let A := tri n t b x * moments σ r u t x
  have he : moments σ r (recenter u w b) t (x+2*t*b) =
      Matrix.of (fun i j => wave σ (w j)*A i j) := by
    ext i j
    rw [Matrix.of_apply,show A = tri n t b x * moments σ r u t x from rfl,
      Matrix.mul_apply]
    exact tri_column σ (r j) (w j) ht b x (u j) i
  rw [he,Matrix.det_mul_row,wave_total]
  unfold A
  rw [Matrix.det_mul,tri_det,mul_assoc]

end Lattice

end
end HeatKernel.FirstFoot
