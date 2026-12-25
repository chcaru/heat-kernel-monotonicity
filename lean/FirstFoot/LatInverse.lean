/-
Inversion invariance of the wrapped function on all traceless turns.
-/
import FirstFoot.LatOpposite

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

def opposite (n : ℕ) : Equiv.Perm (Fiber n 0) where
  toFun v := ⟨-v.val,by simp [sum_neg_distrib,v.property]⟩
  invFun v := ⟨-v.val,by simp [sum_neg_distrib,v.property]⟩
  left_inv := by intro v; ext i; simp
  right_inv := by intro v; ext i; simp

theorem level_neg (t : ℝ) (u : Vec n) (r : Orders n) :
    level r t (-u) 0 = phase r * level r t u 0 := by
  rw [level,level,← (opposite n).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun v => lifted_neg r t u v.val

theorem inversion (t : ℝ) (u : Vec n) : wrap t (-u) = wrap t u := by
  rw [wrap,wrap,orders_neg,level_neg,normal_neg,mul_div_mul_left _ _ (phase_ne _)]

theorem inverted_order (t : ℝ) (u : Vec n) (p : Equiv.Perm (Fin n)) :
    wrap t (-(u ∘ p)) = wrap t u := by rw [inversion,symmetric]

end Lattice

end
end HeatKernel.FirstFoot
