/-
Tilting converts a lower bound on the logarithmic derivative to monotonicity of a ratio.
-/
import ClassicalGroups.OddsIdentity

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle.Travel
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} (a : Travel n)


def shifted (t : ℝ) (i : ℕ) := exp (2*t) * a.odds t i

theorem factorP (t : ℝ) (m : ℕ) (k : ℤ) :
    P (a.shifted t) m k = exp (2*t*k) * P (a.odds t) m k := by
  induction m generalizing k with
  | zero =>
    by_cases h : k = 0 <;> simp [P,h]
  | succ m ih =>
    simp only [P,ih,shifted,Int.cast_sub,Int.cast_one]
    rw [mul_mul_mul_comm (exp _) _ (exp _),← exp_add,show 2*t+2*t*(k-1:ℝ)=2*t*k by ring]
    ring

theorem shifted_lower (ht : 0 < T) {m : ℕ} (hm : 0 < m) :
    (exp (2*T)*a.price T 0/2) * P (a.shifted T) (2*m) m ≤ P (a.shifted T) (2*m) (m+1) := by
  rw [factorP,factorP,Int.cast_add,Int.cast_one,Int.cast_natCast,mul_add,mul_one,exp_add]
  linarith only [mul_le_mul_of_nonneg_left (a.lower ht hm)
    (mul_pos (exp_pos (2*T*(m:ℝ))) (exp_pos (2*T))).le]

theorem middle_pos (ht : 0 < T) (m : ℕ) : 0 < P (a.shifted T) (2*m) m := by
  obtain ⟨c,hc,he⟩ := a.factor ht m
  have h := he 0
  rw [zero_add] at h
  rw [a.factorP,h]
  exact mul_pos (exp_pos _) (mul_pos hc (trunc_zero _ _ _))

def oddsRatio (m : ℕ) (T : ℝ) :=
  exp T * (P (a.shifted T) (2*m) (m+1) / P (a.shifted T) (2*m) m)

theorem shifted_ratio (ht : 0 < T) (m : ℕ) :
    a.oddsRatio m T = exp (3*T) * (a.freq ht m 1 / a.freq ht m 0) := by
  obtain ⟨c,hc,he⟩ := a.factor ht m
  have h1 := he 1
  rw [add_comm (1:ℤ)] at h1
  have h0 := he 0
  rw [zero_add] at h0
  rw [oddsRatio,factorP,factorP,h1,h0,Int.cast_add,Int.cast_one,mul_add,mul_one,
    exp_add,show 3*T=T+2*T by ring,exp_add T]
  have hf : 0 < a.freq ht m 0 := trunc_zero _ _ _
  field_simp

theorem ratio_limit (ht : 0 < T) (b : Fin n) :
    Tendsto (fun m => a.oddsRatio m T) atTop
      (𝓝 (exp (3*T)*Winding.coefficient b (π^2/T) 1)) := by
  simp_rw [a.shifted_ratio ht]
  let R := a.row ht
  rw [R.coefficient_identity b (ShortTime.flip_pos ht) (ShortTime.flip_flip T)]
  have h := (R.tails.active 0).conv
  exact ((h.entries 1).div (h.entries 0) R.mass_zero.ne').const_mul _
end
end HeatKernel.FirstFoot.Middle.Travel
