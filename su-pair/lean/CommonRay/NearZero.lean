/-
The logarithmic small-time law tests a time measure near zero.
It is enough to query points arbitrarily close to the pole.
-/
import CommonRay.Mixture
import CommonRay.Criterion

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β t : ℝ} {f : SU n → ℝ}

theorem distance_test (hn : 4 ≤ n) (h : Axes B) {b : ℝ} (hb : 0 < b) :
    ∃ x : SU n, x ≠ 1 ∧ (h.space.dist 1 x)^2 < 4*b := by
  obtain ⟨X,hX,_,_,_,hc,_,_,_,_,hr⟩ := common hn zero_lt_one h
  obtain ⟨h0,_,hd,_⟩ := hr 1
  let r := min (√(cost X)) (√b)
  have hp : 0 < r := lt_min (sqrt_pos_of_pos hc) (sqrt_pos_of_pos hb)
  have he := hd 0 r le_rfl hp.le (min_le_left _ _)
  rw [h0,sub_zero] at he
  refine ⟨arc 1 X hX r,fun hh => ?_,?_⟩
  · have hz : h.space.dist (1:SU n) 1 = 0 := by
      letI := h.space.toPseudoMetricSpace
      exact dist_self _
    rw [hh,hz] at he
    exact hp.ne he
  rw [he]
  have hl : r^2 ≤ (√b)^2 := pow_le_pow_left₀ hp.le (min_le_right _ _) _
  rw [sq_sqrt hb.le] at hl
  linarith

theorem near_zero_test (hn : 4 ≤ n) {b : ℝ} (hb : 0 < b) :
    ∃ x : SU n, x ≠ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, damp b t ≤ C * density t x := by
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  obtain ⟨x,hx,hd⟩ := distance_test hn h hb
  obtain ⟨a,ha,hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((lower_rate hp h _ _ hd).eventually (eventually_gt_atTop 1))
  let u := min a 1
  have hu : 0 < u := lt_min ha zero_lt_one
  have hc : ContinuousOn (fun t => density t x) (Set.Icc u 1) :=
    (kernel_bounds (show 2 ≤ n by omega)).joint.comp
      (f := fun t => (t,x)) (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hu.trans_le ht.1,Set.mem_univ _⟩)
  obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_isMinOn
    ⟨u,Set.left_mem_Icc.mpr (min_le_right _ _)⟩ hc
  have hs' := density_pos hp (hu.trans_le hs.1) x
  refine ⟨x,hx,max 1 (density s x)⁻¹,zero_le_one.trans (le_max_left _ _),fun t ht => ?_⟩
  have ht' := density_pos hp ht.1 x
  rcases lt_or_ge t u with hh|hh
  · have ht0 : 1 < zoom (4*b) t * heat t 1 x :=
      hl ⟨ht.1,hh.trans_le (min_le_left _ _)⟩
    have hz : zoom (4*b) t = (damp b t)⁻¹ := by
      rw [zoom,damp,neg_div,exp_neg,inv_inv,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
    rw [heat,inv_one,one_mul,hz,← div_eq_inv_mul,one_lt_div (damp_pos _ _)] at ht0
    exact ht0.le.trans (le_mul_of_one_le_left ht'.le (le_max_left _ _))
  have hw : density s x ≤ density t x := he (show t ∈ Set.Icc u 1 from ⟨hh,ht.2.le⟩)
  refine (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb.le) ht.1.le)).trans ?_
  exact (one_le_inv_mul₀ hs').mpr hw |>.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le)

end
end HeatKernel.FirstFoot.CommonRay
