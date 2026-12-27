/-
Neighboring transpositions suffice to treat every permutation of the turns.
-/
import FirstFoot.LatOriented

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ} {i j : Fin n}

theorem swap_neighbor (t : ℝ) (u : Vec n) (hij : i.val+1 = j.val) :
    wrap t (u ∘ Equiv.swap i j) = wrap t u := by
  have hi : i ≠ j := by omega
  by_cases h : wall (u i-u j)
  · exact swap_equal t hi h
  have hf : factors (u ∘ Equiv.swap i j) = factors u := by
    rw [factors,factors,orders_swap hij h]
    exact Equiv.prod_comp (Equiv.swap i j) (fun i => ((orders u i).factorial:ℝ))
  rw [wrap,wrap,orders_swap hij h,permute_level,normal,normal,hf,sine_swap hij h,
    Equiv.Perm.sign_swap hi]
  simp

theorem swap_lt {i j : Fin n} (t : ℝ) (u : Vec n) (h : i < j) :
    wrap t (u ∘ Equiv.swap i j) = wrap t u := by
  by_cases hij : i.val+1 = j.val
  · exact swap_neighbor t u hij
  let l : Fin n := ⟨i.val+1,by omega⟩
  have hi : i.val+1 = l.val := rfl
  have hl : l < j := by omega
  rw [← Equiv.swap_mul_swap_mul_swap hl.ne' h.ne']
  change wrap t (((u ∘ Equiv.swap l i) ∘ Equiv.swap j l) ∘ Equiv.swap l i) = _
  rw [Equiv.swap_comm l i,Equiv.swap_comm j l,swap_neighbor t _ hi,swap_lt t _ hl,
    swap_neighbor t _ hi]
termination_by j.val-i.val
decreasing_by omega

theorem symmetric (t : ℝ) (u : Vec n) (p : Equiv.Perm (Fin n)) :
    wrap t (u ∘ p) = wrap t u := by
  induction p using Equiv.Perm.swap_induction_on generalizing u with
  | one => rfl
  | swap_mul p i j he ih =>
    change wrap t ((u ∘ Equiv.swap i j) ∘ p) = _
    rw [ih]
    rcases he.lt_or_gt with hl | hg
    · exact swap_lt t u hl
    rw [Equiv.swap_comm]
    exact swap_lt t u hg

end Lattice

end
end HeatKernel.FirstFoot
