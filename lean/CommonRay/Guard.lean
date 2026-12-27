/-
One local integrable bound works for all the radial second derivatives
on the edge. Its time dependence is exactly the two-ended envelope.
-/
import CommonRay.EarlyCurvature

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {ν : Measure ℝ}

theorem compare_fast (hn : 2 ≤ n) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : a ≤ t) :
    fast n t ≤ exp (b/a) * envelope n b t := by
  rw [envelope]
  split
  · exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr (div_pos hb ha).le)
  have he : 0 < t := ha.trans_le ht
  rw [damp,fast,← exp_add,neg_div,exp_le_exp]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (gap_pos hn).le).trans
    (by linarith [div_le_div_of_nonneg_left hb.le ha ht])

theorem guard (d : ℕ) (hν : Admissible (d+2) ν)
    (g : SU (d+2)) (hg : g ≠ 1) :
    ∃ U ∈ 𝓝 g, ∃ M : ℝ → ℝ, Integrable M ν ∧ (∀ t, 0 ≤ M t) ∧
      ∀ t, 0 < t → ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ U,
        |bending (by omega) (axis d y) t x| ≤ M t := by
  obtain ⟨b,hb,U,hU,a,ha,he⟩ := axis_early d g hg
  obtain ⟨C,hC,hl⟩ := axis_far d ha.1
  let A := max 1 (C * exp (b/a))
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨U,hU,_,(hν.moment b hb).const_mul A,fun t =>
    mul_nonneg (zero_le_one.trans hA) (envelope_pos _ _ _).le,fun t ht y hy x hx => ?_⟩
  rcases lt_or_ge t a with hh|hh
  · rw [envelope,if_neg (hh.trans_le ha.2).not_ge]
    exact (he t ⟨ht,hh⟩ y hy x hx).trans (le_mul_of_one_le_left (damp_pos _ _).le hA)
  apply (hl _ hh y hy x).trans
  refine (mul_le_mul_of_nonneg_left (compare_fast (by omega : 2 ≤ d+2) ha.1 hb hh) hC).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (envelope_pos _ _ _).le

end
end HeatKernel.FirstFoot.CommonRay
