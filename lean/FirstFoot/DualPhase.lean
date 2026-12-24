/-
Reflection gives the total phase without a choice of argument.
-/
import FirstFoot.DualLead

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ}

def shiftPhase (n : ℕ) (v : ℝ) (j : ℤ) := Complex.exp (-(xi n j * v))

def turnPhase (n : ℕ) (v : ℝ) := Complex.exp ((n:ℂ)*π*I*v)

theorem character_factor (n r : ℕ) (y v : ℝ) (j : ℤ) :
    character n r y v j = shiftPhase n v j * character n r y 0 j := by
  unfold character shiftPhase
  rw [sub_zero,Complex.ofReal_sub,mul_sub,sub_eq_neg_add,Complex.exp_add]
  ring

theorem xi_sum (n : ℕ) : ∑ i : Fin n, xi n i.val = -(n*π*I) := by
  have hh (i : Fin n) : xi n i.val + xi n (Fin.revPerm i).val = -(2*π*I) := by
    have he : (i.val:ℂ)+(↑(Fin.revPerm i).val:ℂ)+1 = n := by
      exact_mod_cast (show i.val+(Fin.revPerm i).val+1 = n by simp [Fin.val_rev]; omega)
    unfold xi freq
    push_cast
    linear_combination 2*π*I*he
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => xi n i.val),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linear_combination he / 2

theorem phase_product (n : ℕ) (v : ℝ) :
    ∏ i : Fin n, shiftPhase n v i.val = turnPhase n v := by
  unfold shiftPhase turnPhase
  rw [← Complex.exp_sum,sum_neg_distrib,← sum_mul,xi_sum,neg_mul,neg_neg]

theorem shift_end (n : ℕ) (v : ℝ) :
    shiftPhase n v n = shiftPhase n v 0 * Complex.exp (-2*(n*π*I*v)) := by
  unfold shiftPhase xi freq
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end DualHeat

end
end HeatKernel.FirstFoot
