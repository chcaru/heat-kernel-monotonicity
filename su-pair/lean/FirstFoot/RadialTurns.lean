/-
Two free turns suffice along the entire radial path. Adding one full turn fixes the winding.
-/
import FirstFoot.RadialLift

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ}

def turns (d : ℕ) (y h : ℝ) : Fin (d+2) → ℝ :=
  Fin.cons ((1+h)*y) (Fin.cons h (fun _ => 0))

def winding (d : ℕ) : Fin (d+2) → ℤ :=
  Fin.cons 0 (Fin.cons 1 (fun _ => 0))

theorem winding_sum (d : ℕ) : ∑ i, winding d i = 1 := by
  simp [winding,Fin.sum_univ_succ]

theorem total_turn (d : ℕ) (y h : ℝ) : 1 + ∑ i, turns d y h i = (1+h)*(1+y) := by
  simp [turns,Fin.sum_univ_succ]
  ring

theorem path (d : ℕ) (y h : ℝ) (i : Fin (d+2)) :
    (1+h)*lift d y i = turns d y h i + winding d i -
      (1 + ∑ j, turns d y h j)/(d+2) := by
  rw [total_turn]
  cases i using Fin.cases
  · simp [turns,lift,winding,center]
    ring
  next i =>
    cases i using Fin.cases <;> simp [turns,lift,winding,center] <;> ring

theorem radial_scale (d : ℕ) (y s : ℝ) (i : Fin (d+2)) :
    (s • lift d y) i = turns d y (s-1) i + winding d i -
      (1 + ∑ j, turns d y (s-1) j)/(d+2) := by
  rw [← path,add_sub_cancel,Pi.smul_apply,smul_eq_mul]

end Radial

end
end HeatKernel.FirstFoot
