/-
The logarithmic invariants of one factor, including its own zero.
-/
import FirstFoot.JetBit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

theorem force_formula (x : ℝ) :
    force (-x) = 4*exp x*(1+exp x)/(1-exp x)^3 := by
  have he : exp x = exp (x/2)^2 := by rw [sq, ← exp_add, add_halves]
  rw [force,neg_div,cosh_eq,sinh_eq,neg_neg,exp_neg,he]
  have hp := exp_pos (x/2)
  rw [show ((exp (x/2))⁻¹+exp (x/2))/2 = (1+exp (x/2)^2)/(2*exp (x/2)) by
    field_simp]
  rw [show ((exp (x/2))⁻¹-exp (x/2))/2 = (1-exp (x/2)^2)/(2*exp (x/2)) by
    field_simp]
  rw [div_pow, div_div_eq_mul_div]
  congr 1
  field_simp
  ring

theorem atom_regular {x : ℝ} (hx : x ≠ 0) :
    (atomJet (exp x)).Regular (-exp x/(1-exp x)) (force (-x)) := by
  have hn : 1-exp x ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (exp_eq_one_iff x).mp hx))
  have hp := exp_pos x
  rw [force_formula]
  unfold Jet.Regular atomJet
  dsimp only
  constructor <;> field_simp
  ring

theorem atom_root : (atomJet (exp 0)).Root (1/2) (force 0) := by
  norm_num [Jet.Root,atomJet]

variable {p : Jet} {u w : ℝ}

theorem reflect_regular (h : p.Regular u w) : (reflect p).Regular (-u) (-w) := by
  unfold Jet.Regular reflect
  dsimp only
  rw [h.1,h.2]
  constructor <;> ring

theorem reflect_root (h : p.Root u w) : (reflect p).Root (-u) (-w) := by
  unfold Jet.Root reflect
  dsimp only
  rw [h.1,h.2.1,h.2.2]
  refine ⟨rfl,?_,?_⟩ <;> ring

end Jets

end
end HeatKernel.FirstFoot
