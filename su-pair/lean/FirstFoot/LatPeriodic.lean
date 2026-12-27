/-
The traceless shift is a bijection of the full lattice, including all collision strata.
-/
import FirstFoot.LatEdges

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

def translate (w : Fin n → ℤ) (hw : ∑ i, w i = 0) (k : ℤ) : Equiv.Perm (Fiber n k) where
  toFun v := ⟨fun i => v.val i + w i,by rw [sum_add_distrib,v.property,hw,add_zero]⟩
  invFun v := ⟨fun i => v.val i - w i,by rw [sum_sub_distrib,v.property,hw,sub_zero]⟩
  left_inv := by intro v; ext i; exact add_sub_cancel_right (v.val i) (w i)
  right_inv := by intro v; ext i; exact sub_add_cancel (v.val i) (w i)

theorem level_move (r : Orders n) (t : ℝ) (u : Vec n) (w : Fin n → ℤ)
    (hw : ∑ i, w i = 0) (k : ℤ) : level r t (move u w) k = level r t u k := by
  rw [level,level,← (translate w hw k).tsum_eq (fun v => lifted r t u v.val)]
  refine tsum_congr fun v => ?_
  have he (i : Fin n) : ((translate w hw k v).val i:ℝ)+u i =
      (v.val i:ℝ)+move u w i := by
    simp only [translate,Equiv.coe_fn_mk,Int.cast_add,move]
    ring
  simp only [lifted,he]

theorem periodic (t : ℝ) (u : Vec n) (w : Fin n → ℤ) (hw : ∑ i, w i = 0) :
    wrap t (move u w) = wrap t u := by
  rw [wrap,wrap,orders_move,normal_move u w hw,level_move _ _ u w hw]

end Lattice

end
end HeatKernel.FirstFoot
