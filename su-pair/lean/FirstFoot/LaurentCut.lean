/-
A bounded coefficient test for division by 1 + y z, including y = 1.
-/
import FirstFoot.LaurentFamily

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

/-- Use the inward geometric series for y ≤ 1 and the outward one for y > 1. -/
def cut (y : ℝ) (k : ℤ) :=
  if y ≤ 1 then (if k ≤ 0 then (-y)^(-k).toNat else 0)
  else (if 0 < k then -((-y)⁻¹^k.toNat) else 0)

variable {y : ℝ} {f g : ℤ → ℝ}

theorem cut_bound (hy : 0 < y) (k : ℤ) : |cut y k| ≤ 1 := by
  unfold cut
  split
  next h =>
    split
    · rw [abs_pow,abs_neg,abs_of_pos hy]
      exact pow_le_one₀ hy.le h
    simp
  next h =>
    split
    · rw [abs_neg,abs_pow,abs_inv,abs_neg,abs_of_pos hy]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge h))
    simp

theorem cut_step (hy : 0 < y) (k : ℤ) :
    cut y k + y*cut y (k+1) = if k = 0 then 1 else 0 := by
  unfold cut
  by_cases h : y ≤ 1
  · simp only [if_pos h]
    rcases lt_trichotomy k 0 with hk|hk|hk
    · rw [if_pos hk.le,if_pos (by omega),if_neg hk.ne,
        show (-k).toNat = (-(k+1)).toNat+1 by omega,pow_succ]
      ring
    · simp [hk]
    rw [if_neg hk.not_ge,if_neg (by omega),if_neg hk.ne']
    ring
  simp only [if_neg h]
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [if_neg hk.not_gt,if_neg (by omega),if_neg hk.ne]
    ring
  · simp [hk,hy.ne']
  rw [if_pos hk,if_pos (by omega),if_neg hk.ne',
    show (k+1).toNat = k.toNat+1 by omega,pow_succ]
  field_simp
  ring

def extract (y : ℝ) (f : ℤ → ℝ) := ∑' k, f k*cut y k

theorem extract_sum (hy : 0 < y) (hf : Summable f) :
    HasSum (fun k => f k * cut y k) (extract y f) := by
  refine Summable.hasSum (Summable.of_norm_bounded hf.abs fun k => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (cut_bound hy k)

theorem extract_smul (x y : ℝ) (f : ℤ → ℝ) : extract y (x • f) = x * extract y f := by
  simp only [extract,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

def linear (y : ℝ) (g : ℤ → ℝ) (j : ℤ) := g j + y*g (j-1)

theorem linear_sum (y : ℝ) (hg : Summable g) : Summable (linear y g) :=
  hg.add (((Equiv.subRight (1:ℤ)).summable_iff.mpr hg).mul_left y)

theorem extract_linear (hy : 0 < y) (hg : Summable g) : extract y (linear y g) = g 0 := by
  have hh : Summable fun k => g k * cut y (k+1) := by
    refine Summable.of_norm_bounded hg.abs fun k => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cut_bound hy _)
  have h := (extract_sum hy hg).add (hh.hasSum.mul_left y)
  have he := h.unique ((hasSum_ite_eq (0:ℤ) (g 0)).congr_fun fun k => by
    rw [mul_left_comm y,← mul_add,cut_step hy]
    by_cases hk : k = 0 <;> simp [hk])
  refine (extract_sum hy (linear_sum y hg)).unique ?_
  rw [← he]
  refine ((extract_sum hy hg).add (((Equiv.subRight (1:ℤ)).hasSum_iff.mpr
    hh.hasSum).mul_left y)).congr_fun fun k => ?_
  simp [linear,add_mul,mul_assoc]

theorem extract_family {F : ℤ → ℤ → ℝ} (hy : 0 < y) (h : Family F)
    (hf : ∀ k, HasSum (fun i => F i k) (f k)) :
    HasSum (fun i => extract y (F i)) (extract y f) := by
  have hs : Summable fun z : ℤ × ℤ => F z.1 z.2 * cut y z.2 := by
    unfold Family at h
    refine Summable.of_norm_bounded h.abs fun z => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cut_bound hy _)
  have he : ∑' i, extract y (F i) = extract y f := by
    unfold extract
    rw [← hs.tsum_prod,← (Equiv.prodComm ℤ ℤ).tsum_eq]
    exact hs.prod_symm.tsum_prod.trans (tsum_congr fun k => ((hf k).mul_right (cut y k)).tsum_eq)
  rw [← he]
  exact hs.prod.hasSum
end Laurent

end
end HeatKernel.FirstFoot
