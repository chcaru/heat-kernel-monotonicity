/-
For a swap of distinct neighbors all lower order counts follow their turns.
-/
import FirstFoot.LatEqual

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ} {i j : Fin n} {u : Vec n}

theorem orders_swap (hij : i.val+1 = j.val) (h : ¬ wall (u i-u j)) :
    orders (u ∘ Equiv.swap i j) = orders u ∘ Equiv.swap i j := by
  funext a
  have h' : ¬ wall (u j-u i) := mt (wall_symm _ _).mp h
  rw [Function.comp_apply,orders,orders,← Equiv.sum_comp (Equiv.swap i j)
    (fun b => if Equiv.swap i j a < b ∧ wall (u (Equiv.swap i j a)-u b) then (1:ℕ) else 0)]
  refine sum_congr rfl fun b _ => ?_
  by_cases hk : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := hk
    simp [h']
  by_cases hl : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := hl
    simp [h]
  simp only [Function.comp_apply,pair_order hij a b hk hl]

def correction (u : Vec n) (i j a b : Fin n) : ℝ :=
  (if i = a then (if j = b then -factor (u i-u j) else 1) else 1) *
  (if j = a then (if i = b then (factor (u i-u j))⁻¹ else 1) else 1)

theorem correction_prod (u : Vec n) (i j : Fin n) :
    (∏ a, ∏ b, correction u i j a b) = -1 := by
  simp only [correction,prod_mul_distrib]
  simp [factor_ne]

end Lattice

end
end HeatKernel.FirstFoot
