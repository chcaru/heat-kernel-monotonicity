/-
The adjacent minor implies the cumulative mixture at every label.
-/
import FirstFoot.LaurentPin
import FirstFoot.LaurentVacancy

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

namespace Laurent

def numerator (P B : ℤ → ℝ) (a : ℝ) (k : ℤ) := P k + D B k - a * B k

variable {X B P Q : ℤ → ℝ} {n : ℕ} {T c : ℝ}

theorem Relation.cdf (h : Relation X c B P Q) (hr : OrderedLift n T X) (ht : 0 < T)
    (hi : Inside X c) (Y : ℤ → ℝ) (j : ℤ) :
    HasSum (fun i => weight X c B i * vacancy Y (X i) j)
      (extract (exp (c-Y j)) (numerator P B (hr.bits ht (Y j)).mean) -
        extract (exp (c-Y j)) Q) := by
  let a := (hr.bits ht (Y j)).mean
  let y := exp (c-Y j)
  have hy : 0 < y := exp_pos _
  have hf : Family (tail X c) := all_sum hr ht hi
  have hh := extract_family hy (hf.right h.test) h.coefficients
  have hs := (hh.add ((hr.bits_mean ht (Y j)).mul_right (extract y B))).neg
  have ha := extract_sum hy ((h.base.add h.deriv).sub (h.test.mul_left a))
  have hb := extract_sum hy ((h.minor.sub h.base).sub h.deriv)
  have he : extract y (numerator P B a) - extract y Q =
      -(extract y (fun k => Q k-P k-D B k) + a*extract y B) := by
    refine (ha.sub (extract_sum hy h.minor)).unique ?_
    refine (hb.add ((extract_sum hy h.test).mul_left a)).neg.congr_fun fun k => ?_
    ring
  rw [he]
  exact hs.congr_fun (fun i => shifted_test hr hi h.test h.zero Y i j)

end Laurent

open Laurent

namespace Motion

variable {n m r : ℕ} {T : ℝ} {M : Motion n (slot+1)} {Y : Trajectory m} {Z : Trajectory r}
  {ht : 0 < T} {B : ℤ → ℝ} {a : ℝ}

/-- Coefficients in the differentiated tail with the tilt held fixed.
The input B is the centered derivative of the signed series P. -/
def pinned (M : Motion n (slot+1)) (Y : Trajectory m) (ht : 0 < T) (B : ℤ → ℝ) (j : ℤ) :=
  extract (exp (M.first T-Y.X T j))
    (numerator (M.P ht) B ((M.chart_row T ht).toOrderedLift.bits ht (Y.X T j)).mean)

theorem MinorIdentity.cdf (h : M.MinorIdentity Y Z ht B a) (j : ℤ) :
    HasSum (fun i => M.weights T B i * vacancy (Y.X T) (M.chart.X T i) j)
      (M.pinned Y ht B j - M.eta Y Z ht a*M.emptyAt Y Z ht j) := by
  rw [← minor_extract M Y Z ht a j]
  exact h.relation.cdf (M.chart_row T ht).toOrderedLift ht (M.inside ht) (Y.X T) j

end Motion

end
end HeatKernel.FirstFoot
