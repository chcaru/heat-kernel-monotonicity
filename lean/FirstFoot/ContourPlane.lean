/-
A normalized primitive for the strip, including each regular point on the top.
-/
import Mathlib.Analysis.Complex.HasPrimitives

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

def pt (x t : ℝ) : ℂ := x + t*Complex.I

@[simp] theorem re (x t : ℝ) : (pt x t).re = x := by simp [pt]
@[simp] theorem im (x t : ℝ) : (pt x t).im = t := by simp [pt]
@[simp] theorem base (x : ℝ) : pt x 0 = x := by simp [pt]

def primitive (f : ℂ → ℂ) (z : ℂ) := Complex.wedgeIntegral 0 z f

open Metric

theorem primitive_deriv {f : ℂ → ℂ} (hr : Continuous fun x : ℝ => f x)
    {x t r : ℝ} (ht : |t| < r) (hd : DifferentiableOn ℂ f (ball (x : ℂ) r)) :
    HasDerivAt (primitive f) (f (pt x t)) (pt x t) := by
  have hz : pt x t ∈ ball (x : ℂ) r := by
    simp [Metric.mem_ball,dist_eq_norm,pt,ht]
  have h := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hz
  refine ((h.const_add (∫ u in (0:ℝ)..x, f u)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_))
  simp only [primitive,Complex.wedgeIntegral,Complex.zero_re,Complex.zero_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,zero_mul,add_zero]
  rw [← add_assoc,intervalIntegral.integral_add_adjacent_intervals
    (hr.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]

end Contour

end
end HeatKernel.FirstFoot
