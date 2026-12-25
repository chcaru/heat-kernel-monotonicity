/-
Two single turns and a block of d repeated turns.
-/
import FirstFoot.LatIdentify

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

def pattern (d : ℕ) : Orders (d+2) :=
  Fin.cons 0 (Fin.cons 0 (consecutive d))

theorem pattern_complete (d : ℕ) (y s : ℝ) :
    Complete (pattern d) (s • lift d y) := by
  intro i k hk
  cases i using Fin.cases
  · simp [pattern] at hk
  next i =>
    cases i using Fin.cases
    · simp [pattern] at hk
    next i =>
      simp only [pattern,Fin.cons_succ,consecutive] at hk
      let j : Fin d := ⟨d-1-k,by omega⟩
      refine ⟨j.succ.succ,?_,?_⟩
      · simp [Pi.smul_apply,lift]
      · simp only [pattern,Fin.cons_succ,consecutive]
        have hj : j.val = d-1-k := rfl
        omega

theorem pattern_sum (d : ℕ) (y s : ℝ) : ∑ i, (s • lift d y) i = 0 := by
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,trace_zero,mul_zero]

def meanShift (d : ℕ) (y s : ℝ) := s*(1+y)/(d+2)

theorem pattern_turns (d : ℕ) (y s : ℝ) :
    recenter (s • lift d y) (winding d) (meanShift d y s) = turns d y (s-1) := by
  funext i
  rw [recenter,radial_scale,total_turn,add_sub_cancel,meanShift]
  ring

theorem pattern_eval (d : ℕ) (y s t x : ℝ) :
    (moments (d+1) (pattern d) (turns d y (s-1)) t x).det =
      (surface d (s-1) (s*y)).eval t x := by
  have he : moments (d+1) (pattern d) (turns d y (s-1)) t x =
      Matrix.of ((surface d (s-1) (s*y)).p t x ∘ consecutive (d+2)) := by
    ext i j
    cases j using Fin.cases
    · simp [moments,turns,pattern,surface,prepend]
    next j =>
      cases j using Fin.cases <;> simp [moments,turns,pattern,surface,prepend,common]
  rw [he]
  rfl

end Lattice

end
end HeatKernel.FirstFoot
