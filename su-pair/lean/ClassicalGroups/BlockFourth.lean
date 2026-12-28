/-
The equal-block quartic is controlled by one edge value and one transverse entry.
-/
import ClassicalGroups.BlockThird

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)}

namespace Family

variable (F : Family n)

theorem step_row (h : Cut S i j) (hk : k ∈ S.erase i) :
    ((n:ℝ)-3)*(∑ a ∈ S, F.ha i j a k) =
      ((n:ℝ)-3)*(F.ha i j k i + F.ha i j k k) -
      ((S.card:ℝ)-2)*(2*F.ha i j k i + F.ha i j k k) := by
  have ht := h.rest hk
  have he (a : Fin n) (ha : a ∈ (S.erase i).erase k) :
      ((n:ℝ)-3)*F.ha i j a k = -(2*F.ha i j k i + F.ha i j k k) :=
    F.ha_outer ht (h.rest (mem_erase.mp ha).2) (mem_erase.mp ha).1.symm
  rw [mul_sum,← add_sum_erase _ _ h.hi,sum_head hk he,
    card_erase_of_mem h.hi,Nat.cast_sub h.card.1,Nat.cast_one,F.ha_symm i j i k]
  ring

theorem step_hessian (h : Cut S i j) (ht : Triple i j k) :
    ((n:ℝ)-3)*D (step S) (D (step S) (F.A i j)) 0 =
      ((n:ℝ)-3)*F.ha i j i i +
      ((S.card:ℝ)-1)*((n:ℝ)-S.card-1)*(2*F.ha i j k i + F.ha i j k k) := by
  rw [D2_step (F.A_smooth i j)]
  change ((n:ℝ)-3)*(∑ a ∈ S, ∑ b ∈ S, F.ha i j a b) = _
  rw [sum_comm,mul_sum]
  have he (l : Fin n) (hl : l ∈ S.erase i) :
      ((n:ℝ)-3)*(∑ a ∈ S, F.ha i j a l) =
      ((n:ℝ)-3)*(F.ha i j k i + F.ha i j k k) -
      ((S.card:ℝ)-2)*(2*F.ha i j k i + F.ha i j k k) := by
    rw [F.step_row h hl,F.ha_out_left ht (h.rest hl),F.ha_out_diag ht (h.rest hl)]
  rw [sum_head h.hi he,sum_head (f := fun a => F.ha i j a i) h.hi
    (fun a ha => F.ha_out_left ht (h.rest ha))]
  ring

theorem equal_identity (h : Cut S i j) (hs : 2*S.card = n) (ht : Triple i j k) :
    4*((n:ℝ)-1)*(n-3)*D (step S) (D (step S) (F.A i j)) 0 =
      n * (((n:ℝ)-4)*F.ha i j i i + ((n:ℝ)-2)^2*F.ha i j k k) := by
  have hh : (S.card:ℝ) = n/2 := by linarith [show (2:ℝ)*S.card = n by exact_mod_cast hs]
  have he := F.step_hessian h ht
  rw [hh] at he
  linear_combination 4*((n:ℝ)-1)*he + ((n:ℝ)-2)^2 * F.ha_middle ht

end Family


theorem Family.equal_neg (F : Family n) (hn : 5 ≤ n) (h : Cut S i j)
    (hs : 2*S.card = n) (ht : Triple i j k)
    (hc : 0 < F.ha i j i i)
    (hd : (2*(n:ℝ)+1)*F.ha i j i i + n*(n-2:ℝ)*F.ha i j k k < 0) :
    D (step S) (D (step S) (F.A i j)) 0 < 0 := by
  have hx : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (2*(n:ℝ)+1)*(n-2)-n*(n-4) := by nlinarith
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*((n:ℝ)-1)*(n-3) from
    mul_nonneg (by linarith) (by linarith))
  rw [F.equal_identity h hs ht]
  linarith [mul_pos hp hc,mul_neg_of_pos_of_neg (by linarith : 0 < (n:ℝ)-2) hd]
end
end HeatKernel.FirstFoot.Branches
