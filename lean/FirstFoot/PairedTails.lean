/-
The canonical product splits into positive and negative exponents
at labels one and zero. Pair the two infinite tails in that order.
-/
import FirstFoot.ProductPhase
import FirstFoot.GeometricFactor
import FirstFoot.Reference

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

def Covered (X : ℤ → ℝ) (c : ℝ) := ∀ i : ℤ, X i+X (1-i) ≤ 2*c
def Inside (X : ℤ → ℝ) (c : ℝ) := X 0 < c ∧ c < X 1

def rightArg (X : ℤ → ℝ) (c : ℝ) (j : ℕ) := c-X (j+1)
def leftArg (X : ℤ → ℝ) (c : ℝ) (j : ℕ) := X (-(j:ℤ))-c

variable {X : ℤ → ℝ} {n : ℕ} {T c θ : ℝ}

theorem Covered.arg (h : Covered X c) (j : ℕ) :
    exp (leftArg X c j) ≤ exp (rightArg X c j) := by
  rw [leftArg,rightArg,exp_le_exp]
  have he := h ((j:ℤ)+1)
  rw [show (1:ℤ)-(j+1) = -(j:ℤ) by ring] at he
  linarith only [he]

theorem paired_series {f : ℤ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun j : ℕ => f (j+1)+f (-(j:ℤ))) s := by
  have he := ((Equiv.neg ℤ).hasSum_iff.mpr h).nat_add_neg_add_one
  exact he.congr_fun fun j => by simp [add_comm]

namespace OrderedLift

theorem right_sum (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) :
    Summable fun j => exp (rightArg X c j) := by
  have hi : Function.Injective (fun j : ℕ => (j:ℤ)+1) := by
    intro i j h
    dsimp at h
    omega
  refine ((hr.summable_odds ht c).comp_injective hi).congr fun j => ?_
  simp [odds,rightArg]

theorem left_sum (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) :
    Summable fun j => exp (leftArg X c j) := by
  have hi : Function.Injective (fun j : ℕ => -(j:ℤ)) := by
    intro i j h
    dsimp at h
    omega
  refine ((hr.summable_odds ht c).comp_injective hi).congr fun j => ?_
  simp [odds,leftArg]

theorem paired_phase (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) (hθ : θ ∈ Set.Ioo 0 π) :
    HasSum (fun j => atom θ (rightArg X c j)+ -atom θ (leftArg X c j)) (centeredPhase X c θ) := by
  refine (paired_series (hr.phase_sum ht c hθ)).congr_fun fun j => ?_
  rw [angleTerm_neg (show -(j:ℤ) ≤ 0 by omega) hθ]
  simp [rightArg,leftArg,angleTerm,show ¬(j:ℤ)<0 by omega]

theorem active_bern {a : ℕ → ℝ} (hs : Summable fun j => exp (a j)) :
    Active (fun j => bern (exp_pos (a j))) :=
  ⟨fun _ => bern_zero _, Summable.of_nonneg_of_le (fun _ => (bern _).size_nonneg)
    (fun _ => size_bern_le _) hs⟩

theorem active_geom {a : ℕ → ℝ} (hs : Summable fun j => exp (a j))
    (ha : ∀ i, exp (a i) ∈ Set.Ioo 0 1) (hd : ∀ j, a j ≤ a 0) :
    Active (fun j => geom (ha j)) := by
  refine ⟨fun j => geom_zero _,Summable.of_nonneg_of_le (fun i => (geom (ha i)).size_nonneg)
    ?_ (hs.mul_right (1/(1-exp (a 0))))⟩
  intro j
  rw [size_geom,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (exp_pos _).le (sub_pos.mpr (ha 0).2)
    (sub_le_sub_left (exp_le_exp.mpr (hd j)) _)

end OrderedLift

end
end HeatKernel.FirstFoot
