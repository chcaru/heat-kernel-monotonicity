/-
Compute the quadratic term after confluence and removal of the
trace. The determinant entries are taken before these operations.
-/
import FootCurvature.Correction
import FootCurvature.Selected

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {t y : ℝ}

def secondEntry (d : ℕ) (y t : ℝ) :=
  entry d (d+2) 0 y t + (d+2)*y*entry d (d+1) 1 y t +
    ((d+1)*(d+2)/2)*y^2*entry d d 2 y t

def normalizedSecond (d : ℕ) (y t : ℝ) :=
  (2*secondEntry d y t / ((d+1)*(d+2))) / entry d d 0 y t

def rate (d : ℕ) (y t : ℝ) :=
  normalizedSecond d y t + t*coefficient d y - (t*coefficient d y)^2

theorem anchor (d : ℕ) (ht : 0 < t) (y : ℝ) :
    entry d d 0 y t = joined d ht y 0 := by
  rw [entry,dif_pos ht,selected,restored,joined_zero]

theorem joined_expansion (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hp : displacement d y = 0) :
    Quadratic (joined d ht y) (joined d ht y 0 * (-(t*coefficient d y)))
      (joined d ht y 0 * normalizedSecond d y t) := by
  have ha := (expand_three (Radial.system d ht y) d 0 0 (by omega)).remove
  have hj : selected d ht y d 0 0 = Edge.coeff (d+1) t y 1 := congrFun (restored d ht y) 1
  simp only [Nat.zero_add,hj] at ha
  rw [← joined] at ha
  rw [ha.first.unique (lead_slope d ht hy hu hp)] at ha
  have hpos : joined d ht y 0 ≠ 0 := by
    rw [joined_zero]
    exact (Edge.coeff_pos (Nat.succ_pos d) ht hy hu 1).ne'
  rw [normalizedSecond,anchor d ht,mul_div_cancel₀ _ hpos,secondEntry]
  simp only [entry,dif_pos ht]
  exact ha

theorem weighted_expansion (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hp : displacement d y = 0) :
    Quadratic (weighted d ht y) 0 (weighted d ht y 0 * rate d y t) := by
  have h := (adjust_expansion d t y).mul (joined_expansion d ht hy hu hp)
  unfold weighted rate
  convert h using 1 <;> ring

end
end HeatKernel.FirstFoot.FootCurvature
