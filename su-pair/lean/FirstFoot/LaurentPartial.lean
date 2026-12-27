/-
Off-diagonal partial fractions and their row sums.
-/
import FirstFoot.LaurentStep

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def jump (i j : ℤ) : ℝ :=
  if 0 < j ∧ j < i then 1 else if i < j ∧ j ≤ 0 then -1 else 0

def coeff (X : ℤ → ℝ) (i j : ℤ) := jump i j - signedBose (X j-X i)

theorem coeff_self (X : ℤ → ℝ) (i : ℤ) : coeff X i i = 0 := by
  simp [coeff,jump]

private theorem interval_sum (a b : ℤ) (hab : a ≤ b) (y : ℝ) :
    HasSum (fun i => if i ∈ Ico a b then y else 0) (((b-a:ℤ):ℝ) * y) := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := Ico a b)
    (f := fun i => if i ∈ Ico a b then y else 0) (fun i hi => if_neg hi)
  rw [sum_congr rfl (g := fun _ => y) (fun _ hi => if_pos hi), sum_const, Int.card_Ico,
    nsmul_eq_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab)] at hs
  exact hs

theorem jump_sum (i : ℤ) : HasSum (jump i) ((i:ℝ)-stepOne i) := by
  rcases le_or_gt i 0 with hi|hi
  · have hs := interval_sum (i+1) 1 (by omega) (-1)
    rw [show (((1-(i+1):ℤ):ℝ)) * -1 = (i:ℝ)-stepOne i by
      rw [stepOne,if_neg hi.not_gt]
      push_cast
      ring] at hs
    refine hs.congr_fun fun j => ?_
    simp only [jump,mem_Ico]
    split_ifs <;> first | omega | rfl
  have hs := interval_sum 1 i (by omega) 1
  rw [Int.cast_sub,Int.cast_one,mul_one] at hs
  rw [stepOne,if_pos hi]
  refine hs.congr_fun fun j => ?_
  simp only [jump,mem_Ico]
  split_ifs <;> first | omega | rfl

variable {X g : ℤ → ℝ} {n : ℕ} {T c : ℝ}

theorem row (hg : Field signedBose X (correction g)) (i : ℤ) :
    HasSum (coeff X i) (g i-1-side i/2) := by
  have hs := (jump_sum i).sub (hg i)
  rw [show (i:ℝ)-stepOne i-correction g i = g i-1-side i/2 by
    unfold stepOne side correction
    split_ifs <;> first | omega | ring] at hs
  exact hs

theorem pair_coeff (hr : OrderedLift n T X) (c : ℝ) {i j : ℤ} (hij : i ≠ j) :
    root X c i*(1-stepOne j)+root X c j*stepOne j =
      -(root X c i-root X c j)*coeff X i j := by
  have he (u v : ℤ) (huv : u < v) :
      (root X c u-root X c v) * signedBose (X v-X u) = root X c v := by
    have hp := sub_pos.mpr (hr.strict huv)
    rw [signedBose_pos hp,bose,show root X c u-root X c v =
      root X c v*(exp (X v-X u)-1) by
        rw [mul_sub,mul_one,root,root,← exp_add,sub_add_sub_cancel]
      ]
    have hd := sub_pos.mpr (one_lt_exp_iff.mpr hp)
    field_simp
  unfold coeff jump stepOne
  rcases hij.lt_or_gt with h|h
  · have H := he _ _ h
    split_ifs <;> first | omega | linarith only [H]
  have H := he _ _ h
  rw [← neg_sub (X i) (X j),signedBose_neg]
  split_ifs <;> first | omega | linarith only [H]

theorem partial_fraction (hr : OrderedLift n T X) (hi : Inside X c)
    {i j : ℤ} (hij : i ≠ j) {k : ℤ} (hk : k ≠ 0) :
    conv (tail X c i) (tail X c j) k =
      -(coeff X i j * tail X c i k + coeff X j i * tail X c j k) := by
  have hne : root X c i ≠ root X c j := fun h =>
    hij (hr.strict.injective (sub_right_inj.mp (exp_injective h)))
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [pair_step hr hi i j hk,pair_coeff hr c hij,pair_coeff hr c hij.symm]
  ring
end Laurent

end
end HeatKernel.FirstFoot
