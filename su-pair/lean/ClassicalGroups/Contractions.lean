/-
The carré du champ of the power sums, and the first Casimir term.
-/
import ClassicalGroups.FirstMoment

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open InnerProductSpace

variable {T : Anti E} (P : group T)

theorem wave_dual (k l : ℕ) : wave P k * T.dual (wave P l) = B P ^ (k+l) := by
  rw [wave,wave,T.dual_mul,rep_dual,B_pow_dual,← mul_assoc,mul_assoc (B P ^ k),
    rep_right,mul_one,← pow_add]

theorem wave_pair (k l : ℕ) :
    tr (wave P k * wave P l) =
      2 * (moment P (k+l):ℂ) - 16 * (moment P (k+l+1):ℂ) + 16 * (moment P (k+l+2):ℂ) := by
  have he : wave P k * wave P l = wave P (k+l) * rep P := by
    rw [wave,wave,wave,← mul_assoc,mul_assoc (B P ^ k),B_comm,← mul_assoc,← pow_add]
  have hu := congrArg (fun A => tr (wave P (k+l) * A)) (B_four P)
  have hm : wave P (k+l) * star (rep P) = B P ^ (k+l) := by rw [wave,mul_assoc,rep_right,mul_one]
  have hw : wave P (k+l) * B P = wave P (k+l+1) := by
    rw [wave,wave,mul_assoc,(B_commute P).eq,← mul_assoc,pow_succ]
  simp only [mul_smul_comm,map_smul,smul_eq_mul,mul_add,map_add,two_smul,mul_one,hm,
    hw,tr_B,wave_trace] at hu
  rw [he]
  linear_combination -hu

namespace Axes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Anti E} {X : ι → Op E}
variable (h : Axes T X) (P : group T)

include h

theorem gamma_moment (k l : ℕ) :
    h.gamma (fun Q => moment Q (k+1)) (fun Q => moment Q (l+1)) P =
    (k+1:ℝ) * (l+1:ℝ) * (moment P (k+l+1) - moment P (k+l+2)) := by
  have he := h.pair (wave P l) (wave P k)
  rw [mul_sub,map_sub,wave_dual,wave_pair,tr_B] at he
  have hr := congrArg Complex.re he
  have hi (i) : (tr (wave P l * X i)).im = 0 :=
    Complex.conj_eq_iff_im.mp (Anti.tr_real (by
      rw [T.twist_mul,wave_fixed,Anti.fixed (h.tangent i)]))
  norm_num [Complex.mul_re,hi] at hr
  unfold gamma
  calc
    _ = ((k+1:ℝ)*(l+1:ℝ)/16) * ∑ i, (tr (wave P l * X i)).re * (tr (wave P k * X i)).re := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [first_moment,first_moment]
      ring
    _ = _ := by rw [hr]; ring

theorem first_casimir (k : ℕ) :
    ∑ i, tr (wave P k * X i * X i) =
      (T.sign - (Module.finrank ℂ E:ℂ)) * tr (wave P k) := by
  simp only [mul_assoc,← map_sum,← mul_sum,h.square_sum,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
end Axes

end Polar
end
end HeatKernel.ClassicalGroups
