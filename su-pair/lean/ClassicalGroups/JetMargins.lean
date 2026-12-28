/-
Numerical margins for the cubic and quartic combinations, using rational inequalities at every degree.
-/
import ClassicalGroups.ScaledRatios

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


theorem inequalities {x a b c : ℝ} (hx : 14 ≤ x) (ha : 0 ≤ a)
    (h2 : 1.78*x ≤ (x+1)*a) (h2' : (x+1)*a ≤ 2.002*x)
    (h3 : 2.67*x*a ≤ (x+2)*b) (h3' : (x+2)*b ≤ 3.003*x*a)
    (h4 : 3.56*x*b ≤ (x+3)*c) :
    -b+3*a-2 < 0 ∧ 0 < c-4*b-3*a^2+12*a-6 := by
  have hp : 0 < x := by linarith
  have hl : 1.6 ≤ a := by apply le_of_mul_le_mul_left _ (by positivity : 0 < x+1);linarith
  have hu : a ≤ 2.01 := by apply le_of_mul_le_mul_left _ (by positivity : 0 < x+1);linarith
  constructor
  · have hb : 2.3*a ≤ b := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < x+2)
      linarith [mul_le_mul_of_nonneg_right hx ha]
    linarith
  have hh : (x+1)*(x+2)*b ≤ 6.1*x^2 := by
    linarith [mul_le_mul_of_nonneg_left h3' (by positivity : 0 ≤ x+1),
      mul_le_mul_of_nonneg_left h2' hp.le,sq_nonneg x]
  have h : (0.44*x+12)*b ≤ (x+3)*5.45 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (x+1)*(x+2))
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 0.44*x+12),
      pow_nonneg (sub_nonneg.mpr hx) 3,sq_nonneg (x-14),hx]
  have he : 4*b-c ≤ 5.45 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < x+3)
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (show a ≤ 2.4 by linarith))]

theorem margins (w : Range (m+1) T) :
    -A m T 3 + 3*A m T 2 - 2 < 0 ∧
      0 < A m T 4 - 4*A m T 3 - 3*(A m T 2)^2 + 12*A m T 2 - 6 := by
  have h2 := A_range w (by decide : 0 < 1) (by decide)
  have h3 := A_range w (by decide : 0 < 2) (by decide)
  have h4 := A_range w (by decide : 0 < 3) (by decide)
  rw [A_first w] at h2
  norm_num only [Nat.cast_one,Nat.cast_ofNat,show (1:ℕ)+1=2 by rfl,
    show (2:ℕ)+1=3 by rfl,show (3:ℕ)+1=4 by rfl] at h2 h3 h4
  apply inequalities w.real (A_pos w (by decide) (by decide)).le <;> linarith
end
end HeatKernel.FirstFoot.EarlyPeak
