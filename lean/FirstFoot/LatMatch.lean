/-
The winding-one representation of the ray gives the traceless Gaussian numerator.
-/
import FirstFoot.LatPattern

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ} {t s y : ℝ} {a : Coeff}

theorem pattern_expansion (ha : Radial.Represents d t y s a) :
    Expansion (d+1) (pattern d) t (recenter (s • lift d y) (winding d) (meanShift d y s)) a := by
  intro x
  have he : ∑ j, turns d y (s-1) j = s-1+s*y := by
    have hh := total_turn d y (s-1)
    linarith
  rw [pattern_turns,he,pattern_eval]
  exact ha x

theorem cost (d : ℕ) (t y s : ℝ) :
    (↑(d+2:ℕ):ℝ)*(t*meanShift d y s^2) =
      t*(s*(1+y))^2/((↑(d+1:ℕ):ℝ)+1) := by
  simp only [Nat.cast_succ,meanShift]
  ring_nf
  field_simp
  ring

theorem numerator (ht : 0 < t) (ha : Radial.Represents d t y s a) :
    level (pattern d) t (s • lift d y) 0 =
      (-1:ℝ)^(d+1) * exp (t*(s*(1+y))^2/(↑(d+1:ℕ)+1)) * a 1 := by
  rw [level_zero ht (pattern_sum d y s) (pattern_complete d y s) (pattern_expansion ha),
    winding_sum,cost]
  simp [wave]

end Lattice

end
end HeatKernel.FirstFoot
