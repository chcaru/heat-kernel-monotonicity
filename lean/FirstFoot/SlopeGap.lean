/-
The frequency window is symmetric. No extra frequency ties with an endpoint.
-/
import FirstFoot.SlopeMix

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {n : ℕ} {i : Fin n} {l : ℤ} {t : ℝ}

theorem separation (i : Fin n) (l : ℤ) :
    isolate i l = 0 ∨ l = i.val ∨
      (freq (n-1) i.val)^2 < (freq (n-1) l)^2 := by
  have hn : (i.val:ℝ) ≤ ↑(n-1:ℕ) := by exact_mod_cast (by omega : i.val ≤ n-1)
  have hi : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  by_cases hl : l < 0
  · right; right
    have hv : (l:ℝ) < 0 := by exact_mod_cast hl
    simp only [freq,Int.cast_natCast]
    nlinarith only [mul_pos (sub_pos.mpr (hv.trans_le hi))
      (sub_pos.mpr (show (l:ℝ) < ↑(n-1:ℕ)-i.val by linarith))]
  by_cases he : l < n
  · let j : Fin n := ⟨l.toNat,by omega⟩
    have hj : (j.val:ℤ) = l := Int.toNat_of_nonneg (by omega)
    by_cases h : i = j
    · exact Or.inr (Or.inl (h ▸ hj.symm))
    left
    rw [← hj,isolate_eval,if_neg h]
  right; right
  have hni := i.isLt
  have hv : (↑(n-1:ℕ):ℝ) < l := by exact_mod_cast (show (↑(n-1:ℕ):ℤ) < l by omega)
  simp only [freq,Int.cast_natCast]
  nlinarith only [mul_pos (sub_pos.mpr (hn.trans_lt hv))
    (sub_pos.mpr (show (↑(n-1:ℕ):ℝ) < l+(i.val:ℝ) by linarith))]

theorem decay_exp (i : Fin n) (t : ℝ) (l : ℤ) :
    decay i t l = exp (-(π^2*((freq (n-1) l)^2-(freq (n-1) i.val)^2))*t⁻¹) := by
  rw [decay,bell,bell,← exp_sub]
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem decay_limit (h : (freq (n-1) i.val)^2 < (freq (n-1) l)^2) :
    Tendsto (fun t => decay i t l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simp only [decay_exp]
  exact tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
    (neg_neg_of_pos (mul_pos (by positivity) (sub_pos.mpr h))))

theorem decay_le (h : (freq (n-1) i.val)^2 ≤ (freq (n-1) l)^2) (ht : 0 < t) (hu : t ≤ 1) :
    decay i t l ≤ decay i 1 l := by
  rw [decay_exp,decay_exp,exp_le_exp,inv_one,mul_one,neg_mul,neg_le_neg_iff]
  exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))
    (one_le_inv₀ ht |>.mpr hu)

end SlopeLimit

end
end HeatKernel.FirstFoot
