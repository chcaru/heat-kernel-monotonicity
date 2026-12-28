/-
Dimension ratios under a unit step, a common translation and a reflection.
-/
import ClassicalGroups.Residues

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def step (m : Fin n → ℤ) (i : Fin n) := fun j => m j + if j = i then 1 else 0

def scalar (m : Fin n → ℤ) (i : Fin n) := (m i:ℝ)

theorem product (m : Fin n → ℤ) :
    size m = (∏ i, ∏ j ∈ Ioi i, ((m i:ℝ) - m j))/Weyl.factorials n := by
  apply Complex.ofReal_injective
  rw [dimension_real,dimension,vandermonde_product]
  push_cast
  rfl

theorem size_shift (m : Fin n → ℤ) (c : ℤ) : size (fun i => m i + c) = size m := by
  simp [product]

theorem reflect_product (m l : Fin n → ℤ) :
    size (-m) * size (-l) = size m * size l := by
  simp only [product,Pi.neg_apply,Int.cast_neg,div_mul_div_comm,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

theorem separate (i : Fin n) (f : Fin n → ℝ) :
    ∏ r, ∏ s ∈ Ioi r, (if r = i then f s else 1) * (if s = i then f r else 1) =
      ∏ j ∈ univ.erase i, f j := by
  simp only [prod_mul_distrib,prod_ite_eq' _ i (fun _ => f _)]
  have he : ∀ r, (∏ s ∈ Ioi r, if r = i then f s else 1) =
      if r = i then ∏ s ∈ Ioi r, f s else 1 := by
    intro r
    by_cases h : r = i <;> simp [h]
  simp only [he,prod_ite_eq',mem_univ,if_true,mem_Ioi]
  rw [← prod_filter]
  rw [← prod_filter_mul_prod_filter_not (univ.erase i) (fun j => i < j)]
  congr 2 <;> ext j <;> simp <;> omega

theorem step_ratio (hm : Function.Injective m) (i : Fin n) :
    size (step m i) = size m * A (Moves.scalar m) univ i := by
  rw [product,product,A,← separate,div_mul_eq_mul_div,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro s hs
  have h : r ≠ s := (mem_Ioi.mp hs).ne
  have hn : (m r:ℝ) ≠ m s := by exact_mod_cast hm.ne h
  by_cases hr : r = i
  · subst r
    simp [scalar,step,h.symm]
    field_simp;ring
  by_cases hs : s = i
  · subst s
    simp [scalar,step,hr]
    have := sub_ne_zero.mpr hn.symm
    field_simp;ring
  simp [step,hr,hs]


theorem nonneg_step (m : Fin n → ℤ) (i : Fin n) :
    0 ≤ size m * size (step m i) := by
  by_cases h : size m = 0
  · simp [h]
  have hm := (nonsingular m).mp h
  rw [step_ratio hm,← mul_assoc,← sq]
  apply mul_nonneg (sq_nonneg _)
  apply prod_nonneg
  intro j hj
  have hji := (mem_erase.mp hj).1
  rcases lt_or_gt_of_ne (hm.ne hji.symm) with h|h
  · have he : (m i:ℝ)-m j ≤ -1 := by exact_mod_cast (show m i - m j ≤ -1 by omega)
    unfold scalar
    have hn := one_div_le_one_div_of_neg_of_le (by norm_num : (-1:ℝ) < 0) he
    norm_num at hn;rw [one_div];linarith
  unfold scalar
  have : (m j:ℝ) < m i := by exact_mod_cast h
  exact add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr this.le))
end
end HeatKernel.FirstFoot.Moves
