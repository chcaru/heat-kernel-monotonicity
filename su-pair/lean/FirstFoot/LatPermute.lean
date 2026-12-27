/-
Permuting lifts preserves the trace and acts by the sign on ordered determinants.
-/
import FirstFoot.LatPeriodic

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

def permute (p : Equiv.Perm (Fin n)) (k : ℤ) : Equiv.Perm (Fiber n k) where
  toFun v := ⟨v.val ∘ p,(Equiv.sum_comp p v.val).trans v.property⟩
  invFun v := ⟨v.val ∘ p.symm,(Equiv.sum_comp p.symm v.val).trans v.property⟩
  left_inv := by intro v; ext i; simp
  right_inv := by intro v; ext i; simp

theorem permute_level (r : Orders n) (t : ℝ) (u : Vec n) (p : Equiv.Perm (Fin n))
    (k : ℤ) :
    level (r ∘ p) t (u ∘ p) k = ((Equiv.Perm.sign p:ℤ):ℝ)*level r t u k := by
  rw [level,level,← (permute p k).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  exact Matrix.det_permute' p (Matrix.of fun i j =>
      entry t (v.val j+u j) (r j) (consecutive n i))

theorem wall_neg (x : ℝ) : wall (-x) ↔ wall x := by
  simp [wall]

theorem wall_symm (a b : ℝ) : wall (a-b) ↔ wall (b-a) := by
  rw [← neg_sub,wall_neg]

theorem factor_flip (a b : ℝ) (h : ¬ wall (a-b)) : factor (b-a) = -factor (a-b) := by
  rw [← neg_sub]
  simp only [factor,wall_neg,h,if_false,mul_neg,sin_neg]

end Lattice

end
end HeatKernel.FirstFoot
