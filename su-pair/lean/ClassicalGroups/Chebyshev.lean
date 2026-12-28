/-
Coefficients of the even orthogonal one-variable modes at the antipodal endpoint.
-/
import ClassicalGroups.Scalar

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Six

open Family

theorem rates (j : ℕ) : evenSO.rate j = (j:ℝ)^2 := by simp [rate,shift,sq]

theorem telescope {j : ℕ} (hj : 0 < j) (m : ℕ) :
    ∏ i ∈ range m, ((j:ℝ)+1+i)/(j+i:ℝ) = (j+(m:ℝ))/j := by
  induction m with
  | zero => simp [(by positivity : (j:ℝ) ≠ 0)]
  | succ m ih =>
    rw [prod_range_succ,ih]
    push_cast
    field_simp
    ring

theorem leading_const {j : ℕ} (hj : 0 < j) : evenSO.coeff j 0 = (-1:ℝ)^j * 2 := by
  have hr : (∏ i ∈ range j, ((i:ℝ)+1)/(j-i:ℝ)) = 1 := by
    rw [prod_div_distrib,← prod_range_reflect (fun i => (i:ℝ)+1) j]
    have he (i) (hi : i ∈ range j) : ((j-1-i : ℕ):ℝ)+1 = j - (i:ℝ) := by
      have := mem_range.mp hi
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [prod_congr rfl he,div_self]
    exact prod_ne_zero_iff.mpr fun i hi => (sub_pos.mpr (by exact_mod_cast mem_range.mp hi)).ne'
  rw [coeff,if_pos (Nat.zero_le _),Nat.Ico_zero_eq_range,cutoff,show evenSO.shift = 0 from rfl,
    ← prod_inv_distrib,← prod_mul_distrib]
  have he (i) (hi : i ∈ range j) :
      (((j:ℝ) - i) / (j + (↑(0:ℕ):ℝ) + 1 + i))⁻¹ *
        (evenSO.rate (i+1) / (evenSO.rate i - evenSO.rate j)) =
        (-1) * (((j:ℝ)+1+i)/(j+i:ℝ)) * (((i:ℝ)+1)/(j-i:ℝ))^2 := by
    have hi' : (i:ℝ) < j := by exact_mod_cast mem_range.mp hi
    rw [rates,rates,rates,show (i:ℝ)^2-j^2 = -(j-i:ℝ)*(j+i:ℝ) by ring]
    push_cast
    rw [inv_div]
    have := sub_pos.mpr hi'
    field_simp
    ring
  rw [prod_congr rfl he,prod_mul_distrib,prod_mul_distrib,prod_const,card_range,
    prod_pow,hr,telescope hj]
  field_simp
  ring
def column (y : ℝ) : Fin 3 → ℝ := ![1,-2*y,(2/3)*y*(y-1)]

theorem coeff_explicit (j : ℕ) (k : Fin 3) :
    evenSO.scale k * evenSO.coeff j k = evenSO.coeff j 0 * column ((j:ℝ)^2) k := by
  have h0 := evenSO.coeff_rate j 0
  have h1 := evenSO.coeff_rate j 1
  norm_num [rates] at h0 h1
  fin_cases k <;> norm_num [column,Family.scale,alpha,shift,prod_range_succ]
  · linarith
  · linear_combination 2/3 * ((j:ℝ)^2-1) * h0 - 2/3 * h1

def parity (k : ℤ) := (-1:ℝ)^k.natAbs
def fourier (t : ℝ) (k : ℤ) := parity k * exp (-(k:ℝ)^2 * t)
def jetRow (t : ℝ) (k : ℤ) (i : Fin 3) := fourier t k * (-(k:ℝ)^2)^i.rev.val

theorem fold_jet (i k : Fin 3) (t : ℝ) (j : ℕ) :
    evenSO.scale k * evenSO.term i.rev k j t =
      (if j = 0 then 1 else 2) * (column ((j:ℝ)^2) k * jetRow t j i) := by
  rw [term,rates]
  have he : evenSO.coeff j 0 = (if j = 0 then 1 else 2) * (-1:ℝ)^j := by
    rcases j.eq_zero_or_pos with h|h
    · simp [h,coeff_diag,cutoff]
    rw [if_neg h.ne',leading_const h,mul_comm]
  simp only [jetRow,fourier,parity,Int.natAbs_natCast,Int.cast_natCast]
  linear_combination (-(j:ℝ)^2)^i.rev.val * exp (-(j:ℝ)^2*t) * coeff_explicit j k +
    column ((j:ℝ)^2) k * (-(j:ℝ)^2)^i.rev.val * exp (-(j:ℝ)^2*t) * he
end Six
end
end HeatKernel.ClassicalGroups
