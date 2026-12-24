/-
The nearest two labels control every denominator in the weighted Laurent norm.
-/
import FirstFoot.MixedFactor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {X w : Coeff} {t x : ℝ}

theorem worst (hr : OrderedLift m t X) (x : ℝ) (i : ℤ) :
    odds X x i ≤ max (odds X x 0) (odds X x 1) := by
  by_cases hi : i ≤ 0
  · apply le_max_of_le_left
    rw [odds,odds,if_pos hi,if_pos le_rfl]
    exact exp_le_exp.mpr (sub_le_sub_right (hr.strict.monotone hi) _)
  apply le_max_of_le_right
  rw [odds,odds,if_neg hi,if_neg (by decide)]
  exact exp_le_exp.mpr (sub_le_sub_left (hr.strict.monotone (by omega)) _)

theorem cost (hr : OrderedLift m t X) (hi : Inside X x)
    (hw : Summable fun i => |w i| * odds X x i) :
    Family (fun i => w i • tail X x i) := by
  let a := max (odds X x 0) (odds X x 1)
  have ha : 0 < 1-a :=
    sub_pos.mpr (max_lt (odds_lt hr hi 0).2 (odds_lt hr hi 1).2)
  have he (i : ℤ) : HasSum (fun k => |(w i • tail X x i) k|)
      (|w i| * odds X x i / (1-odds X x i)) := by
    rw [mul_div_assoc]
    exact ((tail_cost hr hi i).mul_left |w i|).congr_fun fun k => by simp [abs_mul]
  apply summable_abs_iff.mp
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun i => (he i).summable,?_⟩
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) _ (hw.div_const (1-a))
  intro i
  rw [(he i).tsum_eq]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (odds_pos _ _ _).le)
    ha (sub_le_sub_left (worst hr x i) _)

theorem signed_cost (hw : Family (fun i => w i • tail X x i)) :
    Summable (fun p : ℤ × ℤ => w p.1 * twist (tail X x p.1) p.2) := by
  apply summable_abs_iff.mp
  exact (show Summable _ from hw).abs.congr fun p => by simp [twist,abs_mul]

end Mixed

end
end HeatKernel.FirstFoot
