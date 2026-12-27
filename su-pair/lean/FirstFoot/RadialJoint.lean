/-
The sum of the two next-order terms is a single spatial derivative.
-/
import FirstFoot.RadialAdvance

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ}

theorem main_rows (w : Orders (d+1)) (σ : ℕ) (t x z : ℝ) :
    sample w (join (pureColumn σ z t x 0) (core d σ t x)) =
      minorAt w (bank d σ z 1) t x := by
  rw [split,bank,Gaussian.expand w (has_lower d σ z 0),bank]
  simp only [core_matches]

theorem joint (d σ : ℕ) (t x z : ℝ) :
    pairDet d σ t x 0 z d 1 + pairDet d σ t x 0 z (d+1) 0 =
      -(2*t)*(bank (d+1) σ z 1).slope t x := by
  rw [← by_turns,by_orders,anchor,main_rows,Terminal.slope_order]

end Radial

end
end HeatKernel.FirstFoot
