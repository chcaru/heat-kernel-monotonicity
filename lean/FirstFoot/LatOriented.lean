/-
An adjacent interchange of distinct turns changes the oriented denominator by a sign.
-/
import FirstFoot.LatAdjacent

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ} {i j : Fin n} {u : Vec n}

def pair (u : Vec n) (a b : Fin n) := if a < b then factor (u a-u b) else 1

theorem pair_swap (hij : i.val+1 = j.val) (h : ¬ wall (u i-u j)) (a b : Fin n) :
    pair (u ∘ Equiv.swap i j) a b =
      correction u i j a b * pair u (Equiv.swap i j a) (Equiv.swap i j b) := by
  have hi : i < j := by omega
  by_cases hk : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := hk
    simp [correction,pair,hi,hi.not_gt,hi.ne',factor_flip _ _ h]
  by_cases hl : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := hl
    simp [correction,pair,hi,hi.not_gt,hi.ne,factor_ne]
  have he : correction u i j a b = 1 := by
    unfold correction
    split_ifs <;> first | omega | simp
  rw [he,one_mul]
  simp only [pair,Function.comp_apply,pair_order hij a b hk hl]

theorem sine_swap (hij : i.val+1 = j.val) (h : ¬ wall (u i-u j)) :
    sine (u ∘ Equiv.swap i j) = -sine u := by
  change (∏ a, ∏ b, pair (u ∘ Equiv.swap i j) a b) = _
  simp only [pair_swap hij h,prod_mul_distrib,correction_prod,neg_one_mul]
  let p := Equiv.swap i j
  have hh (a : Fin n) : (∏ b, pair u (p a) (p b)) = ∏ b, pair u (p a) b :=
    Equiv.prod_comp p _
  change -(∏ a, ∏ b, pair u (p a) (p b)) = _
  simp only [hh]
  rw [Equiv.prod_comp p (fun a => ∏ b, pair u a b)]
  rfl

end Lattice

end
end HeatKernel.FirstFoot
