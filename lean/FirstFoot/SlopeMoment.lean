/-
The first two moments against any covector annihilating the repeated origin.
-/
import FirstFoot.SlopeLeading

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m n : ℕ} {x : ℕ → ℂ}

theorem moment_pair (h : Vanish n (m+1) x 0 m) (y : ℝ) :
    (1-rotor y)*momentAt n (m+1) x y 1 =
      ((1-rotor y)*xi n 0 - rotor y*m*DualHeat.jump)*momentAt n (m+1) x y 0 := by
  induction m generalizing x with
  | zero =>
    simp [momentAt,character]
    ring
  | succ m ih =>
    have hp := ih (prefix_origin h)
    rw [DualHeat.reduce n (vanishing_sum h) y 1,DualHeat.reduce n (vanishing_sum h) y 0]
    simp [DualHeat.diagonal,Finset.range_one]
    linear_combination (1-rotor y) * hp

end SlopeLimit

end
end HeatKernel.FirstFoot
