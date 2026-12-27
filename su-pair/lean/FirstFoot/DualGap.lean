/-
The interpolation removes every smaller exponent, leaving one possible tie.
-/
import FirstFoot.DualMix

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ} {i : Fin n} {l : ℤ} {t : ℝ}

theorem gap (i : Fin n) (l : ℤ) :
    cardinal i l = 0 ∨ l = i.val ∨ (l = n ∧ i.val = 0) ∨
      (freq n i.val)^2 < (freq n l)^2 := by
  have hn : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hi : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  by_cases hl : l < 0
  · right; right; right
    have hv : (l:ℝ) < 0 := by exact_mod_cast hl
    simp only [freq,Int.cast_natCast]
    nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr (hv.trans_le hi)),
      mul_pos (sub_pos.mpr (hv.trans_le hi)) (sub_pos.mpr (show (l:ℝ) < n-i.val by linarith))]
  by_cases he : l < n
  · let j : Fin n := ⟨l.toNat,by omega⟩
    have hj : (j.val:ℤ) = l := Int.toNat_of_nonneg (by omega)
    by_cases h : i = j
    · exact Or.inr (Or.inl (h ▸ hj.symm))
    left
    rw [← hj,cardinal_eval,if_neg h]
  by_cases ht : l = n ∧ i.val = 0
  · exact Or.inr (Or.inr (Or.inl ht))
  right; right; right
  have hv : (n:ℝ) ≤ l := by exact_mod_cast (show (n:ℤ) ≤ l by omega)
  have hp : (n:ℝ) < l+(i.val:ℝ) := by
    exact_mod_cast (show (n:ℤ) < l+i.val by omega)
  simp only [freq,Int.cast_natCast]
  nlinarith [mul_pos (sub_pos.mpr (hn.trans_le hv)) (sub_pos.mpr hp)]

theorem ratio_exp (i : Fin n) (t : ℝ) (l : ℤ) :
    ratio i t l = exp (-(π^2*((freq n l)^2-(freq n i.val)^2))*t⁻¹) := by
  rw [ratio,bell,bell,← exp_sub]
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem ratio_limit (h : (freq n i.val)^2 < (freq n l)^2) :
    Tendsto (fun t => ratio i t l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simp only [ratio_exp]
  exact tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
    (neg_neg_of_pos (mul_pos (by positivity) (sub_pos.mpr h))))

theorem ratio_le (h : (freq n i.val)^2 ≤ (freq n l)^2) (ht : 0 < t) (hu : t ≤ 1) :
    ratio i t l ≤ ratio i 1 l := by
  rw [ratio_exp,ratio_exp,exp_le_exp,inv_one,mul_one,neg_mul,neg_le_neg_iff]
  exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))
    (one_le_inv₀ ht |>.mpr hu)

end DualHeat

end
end HeatKernel.FirstFoot
