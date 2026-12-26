/-
Strict increase of the pinned cumulative probabilities follows from the minor.
-/
import FirstFoot.TwoVacancies
import FirstFoot.Pinned

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

open Laurent

namespace Motion

variable {n m r : ℕ} {T : ℝ} {M : Motion n (slot+1)} {Y : Trajectory m} {Z : Trajectory r}
  {ht : 0 < T} {B : ℤ → ℝ} {a : ℝ}

theorem empty_strict (M : Motion n (slot+1)) (Y : Trajectory m) (Z : Trajectory r) (ht : 0 < T) :
    StrictMono (M.emptyAt Y Z ht) := by
  let q := M.triple Y Z ht
  have hr : Full (q.V.plus q.R) :=
    (poles_full (M.chart_row T ht).toOrderedLift ht (M.inside ht)).left _
  have hp : 0 < q.H.hit (q.V.plus q.R) := by rw [q.hitH]; exact q.pos
  intro i j hij
  have h := ordered_extract (Y.row T ht) ht (M.first T) hr hij
  dsimp only at h
  rw [vacancy_extract,vacancy_extract] at h
  exact div_lt_div_of_pos_right h hp

theorem MinorIdentity.strict (hw : M.MinorIdentity Y Z ht B a)
    (hd : ∀ i, 0 ≤ M.weights T B i) :
    StrictMono (M.pinned Y ht B) := by
  intro i j hij
  have he := mul_lt_mul_of_pos_left (M.empty_strict Y Z ht hij) (M.eta_pos Y Z ht hw.scale)
  have hv := hasSum_le (fun k => mul_le_mul_of_nonneg_left
    (show vacancy (Y.X T) (M.chart.X T k) i ≤ vacancy (Y.X T) (M.chart.X T k) j from
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (exp_le_exp.mpr
          (sub_le_sub_left ((Y.row T ht).strict.monotone hij.le) _)) _)) (hd k))
    (hw.cdf i) (hw.cdf j)
  linarith only [he,hv]

end Motion

end
end HeatKernel.FirstFoot
