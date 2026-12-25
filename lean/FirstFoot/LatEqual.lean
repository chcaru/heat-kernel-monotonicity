/-
Swapping coincident circle points is already a traceless translation.
-/
import FirstFoot.LatPermute

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ} {i j : Fin n} {u : Vec n}

theorem swap_equal (t : ℝ) (hij : i ≠ j) (h : wall (u i-u j)) :
    wrap t (u ∘ Equiv.swap i j) = wrap t u := by
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
  have he : (k:ℝ) = u i-u j := by
    rw [mul_comm π] at hk
    exact mul_right_cancel₀ pi_pos.ne' hk
  let w (l : Fin n) : ℤ := (if j = l then k else 0) - (if i = l then k else 0)
  have hw : ∑ l, w l = 0 := by simp [w,sum_sub_distrib]
  have hh : u ∘ Equiv.swap i j = move u w := by
    funext l
    by_cases hi : l = i
    · subst l
      simp [w,move,hij.symm,he]
    by_cases hj : l = j
    · subst l
      simp [w,move,hij,he]
    simp [w,move,Ne.symm hi,Ne.symm hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hh,periodic _ _ _ hw]

theorem pair_order (hij : i.val+1 = j.val) (a b : Fin n)
    (h : ¬ (a=i ∧ b=j)) (k : ¬ (a=j ∧ b=i)) :
    (a < b ↔ Equiv.swap i j a < Equiv.swap i j b) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

end Lattice

end
end HeatKernel.FirstFoot
