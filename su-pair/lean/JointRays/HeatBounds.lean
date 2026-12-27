/-
Propagate the minimum and maximum on a positive time slice. Combined
with the two sides of the short-time law this gives comparisons by
one pure exponential at every positive time, also for cut points.
-/
import JointRays.Weight

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

open scoped MatrixHeat
open MatrixHeat (haar haar_integrable density_pos haar_mass)
variable {B : Fin d → Mat n} {x y : SU n}

theorem time_slice (hn : 0 < n) (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t, a < t → ∀ x y : SU n, c ≤ heat t x y ∧ heat t x y ≤ C := by
  letI := MatrixHeat.su_compact hn
  have hc := Weyl.density_cont hn ha
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn ⟨1,trivial⟩ hc.continuousOn
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨1,trivial⟩ hc.continuousOn
  refine ⟨_,_,density_pos hn ha v,density_pos hn ha w,fun t ht x y => ?_⟩
  have hp := sub_pos.mpr ht
  have f := Weyl.density_cont hn hp
  have hi := haar_integrable hn (f.mul (hc.comp (continuous_const.mul continuous_id :
    Continuous (fun z => x⁻¹*y*z))))
  have lo := integral_mono ((haar_integrable hn f).mul_const (density a v)) hi
    (fun z => mul_le_mul_of_nonneg_left (hv (show x⁻¹*y*z ∈ Set.univ from trivial))
      (density_pos hn hp z).le)
  have up := integral_mono hi ((haar_integrable hn f).mul_const (density a w))
    (fun z => mul_le_mul_of_nonneg_left (hw (show x⁻¹*y*z ∈ Set.univ from trivial))
      (density_pos hn hp z).le)
  simp only [Pi.mul_apply,Function.comp_apply,integral_mul_const,haar_mass hn hp,one_mul,
    MatrixHeat.product hn hp ha,sub_add_cancel] at lo up
  exact ⟨lo,up⟩

theorem zoom_damp (b t : ℝ) : zoom (4*b) t = (damp b t)⁻¹ := by
  rw [zoom,damp,neg_div,exp_neg,inv_inv,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem heat_above (hn : 0 < n) (h : Axes B)
    (hh : (h.space.dist x y)^2/4 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 < t → c*damp b t ≤ heat t x y := by
  have hb : 0 < b := by nlinarith [sq_nonneg (h.space.dist x y)]
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((lower_rate hn h x y (c := 4*b) (by linarith)).eventually (eventually_gt_atTop 1))
  obtain ⟨c,_,hc,_,hs⟩ := time_slice hn (half_pos hδ)
  refine ⟨min 1 c,lt_min zero_lt_one hc,fun t ht => ?_⟩
  rcases lt_or_ge t δ with h'|h'
  · have hh' : 1 < zoom (4*b) t * heat t x y := he ⟨ht,h'⟩
    rw [zoom_damp,← div_eq_inv_mul,one_lt_div (damp_pos _ _)] at hh'
    exact (mul_le_of_le_one_left (damp_pos b t).le (min_le_left _ _)).trans hh'.le
  have hv : damp b t ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb.le) ht.le)
  apply le_trans _ (hs t ((half_lt_self hδ).trans_le h') x y).1
  exact (mul_le_of_le_one_right (le_min zero_le_one hc.le) hv).trans (min_le_right _ _)

theorem heat_below (hn : 0 < n) (h : Axes B) (hb : 0 < b)
    (hh : b < (h.space.dist x y)^2/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → heat t x y ≤ C*damp b t := by
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((upper_rate hn h x y (c := 4*b) (by linarith)).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨_,C,_,hc,hs⟩ := time_slice hn (half_pos hδ)
  refine ⟨max 1 (C/damp b δ),zero_lt_one.trans_le (le_max_left _ _),fun t ht => ?_⟩
  rcases lt_or_ge t δ with h'|h'
  · have hh' : zoom (4*b) t * heat t x y < 1 := he ⟨ht,h'⟩
    rw [zoom_damp,← div_eq_inv_mul,div_lt_one (damp_pos _ _)] at hh'
    exact hh'.le.trans (le_mul_of_one_le_left (damp_pos b t).le (le_max_left _ _))
  have hv : damp b δ ≤ damp b t := by
    simp only [damp,neg_div,exp_le_exp,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hb.le hδ h'
  apply (hs t ((half_lt_self hδ).trans_le h') x y).2.trans
  exact (div_le_iff₀ (damp_pos _ _)).mp ((div_le_div_of_nonneg_left hc.le
    (damp_pos b δ) hv).trans (le_max_right _ _))

end
end HeatKernel.FirstFoot.JointRays
