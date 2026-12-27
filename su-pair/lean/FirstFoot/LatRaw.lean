/-
Absolute convergence for every traceless lift and every list of derivative orders.
-/
import FirstFoot.LatStrict

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ} {t : ℝ}

theorem unweighted (r k : ℕ) (ht : 0 < t) (b : ℝ) :
    HasSum (fun j : ℤ => entry t (j+b) r k) (pureColumn 0 b t 0 r k) := by
  simpa [weight,wave] using entry_sum 0 r k ht b 0

theorem summation (r : Orders n) (u : Vec n) (ht : 0 < t) (k : ℤ) :
    HasSum (fun v : Fiber n k => lifted r t u v.val) (level r t u k) := by
  have hs : HasSum (lifted r t u) (stripped 0 r u t 0).det :=
    expand (A := stripped 0 r u t 0)
      (a := fun i j v => entry t (v+u j) (r j) (consecutive n i))
      (fun i j => unweighted (r j) (consecutive n i) ht (u j))
  exact (hs.summable.subtype (fun v => ∑ i, v i = k)).hasSum

def wall (x : ℝ) : Prop := sin (π*x) = 0

instance (x : ℝ) : Decidable (wall x) := inferInstanceAs (Decidable (sin (π*x) = 0))

def factor (x : ℝ) := if wall x then π*cos (π*x) else sin (π*x)

theorem factor_ne (x : ℝ) : factor x ≠ 0 := by
  rw [factor]
  split
  · rename_i h
    exact mul_ne_zero pi_pos.ne' (fun he => by
      have hh := sin_sq_add_cos_sq (π*x)
      rw [show sin (π*x) = 0 from h,he] at hh
      norm_num at hh)
  exact ‹¬ wall x›

theorem wall_zero : wall 0 := by simp [wall]

theorem factor_zero : factor 0 = π := by simp [factor,wall_zero]

end Lattice

end
end HeatKernel.FirstFoot
