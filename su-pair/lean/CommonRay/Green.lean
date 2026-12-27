/-
The mean-zero Green kernel solves the normalized Poisson equation
in distribution at every pole, by integrating the heat equation.
-/
import CommonRay.Test

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β t : ℝ} {f : SU n → ℝ}

theorem pairing_source (hn : 0 < n) (a : SU n) (hf : Continuous f) :
    Tendsto (pairing hn a f) (𝓝[>] 0) (𝓝 (f a - ∫ x, f x ∂haar hn)) := by
  have hu := (heat_from hn (canonical_frame ⟨0,hn⟩) a).source _ hf
  apply (hu.sub_const (∫ x, f x ∂haar hn)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (pairing_sub hn a hf ht).symm

theorem pairing_limit (hn : 2 ≤ n) (a : SU n) (hf : Continuous f) :
    Tendsto (pairing (by omega : 0 < n) a f) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := paired_bound hn a hf
  have ht : Tendsto (fast n) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const (gap_pos hn))
  have hu := ht.const_mul A
  rw [mul_zero] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hb := hA _ (zero_lt_one.trans_le ht)
  rw [weight,if_pos ht] at hb
  exact (norm_integral_le_integral_norm _).trans hb

theorem pairing_int (hn : 2 ≤ n) (a : SU n) (hf : Continuous f) :
    IntegrableOn (pairing (by omega : 0 < n) a f) (Set.Ioi 0) := by
  have hi := (paired_potential hn a hf zero_lt_one).2.1
  rw [powerLaw,integrable_withDensity_iff (power_measurable _) (power_finite _)] at hi
  refine hi.congr ?_
  filter_upwards [power_ae 1] with t ht
  simp [ht]

theorem green (hn : 2 ≤ n) (h : Axes B) (a : SU n) (hf : h.Regular f) :
    let hp : 0 < n := by omega
    (∫ x, potential 1 (a⁻¹*x) * h.beltrami f x ∂haar hp) =
      (∫ x, f x ∂haar hp) - f a := by
  have hp : 0 < n := by omega
  have hr : MatrixHeat.Regular f := (h.regular_iff hp _).mp hf
  have hu := beltrami_cont hp h hf
  have he := (paired_potential hn a hu zero_lt_one).2.2
  simp only [sub_self,rpow_zero,one_mul,Gamma_one,div_one] at he
  let F := fun t => if 0 < t then pairing hp a f t else f a - ∫ x, f x ∂haar hp
  have h₀ : F 0 = f a - ∫ x, f x ∂haar hp := if_neg (lt_irrefl _)
  have hc : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← Set.Ioi_insert,continuousWithinAt_insert_self,ContinuousWithinAt,h₀]
    apply (pairing_source hp a hr.cont).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (if_pos ht).symm
  have hd (t) (ht : t ∈ Set.Ioi (0:ℝ)) : HasDerivAt F (pairing hp a (h.beltrami f) t) t := by
    apply (pairing_deriv hp h a hf ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with s hs
    exact if_pos hs
  have hl : Tendsto F atTop (𝓝 0) :=
    (pairing_limit hn a hr.cont).congr' ((eventually_gt_atTop 0).mono fun _ ht => (if_pos ht).symm)
  refine he.trans ((integral_Ioi_of_hasDerivAt_of_tendsto hc hd (pairing_int hn a hu) hl).trans ?_)
  rw [h₀,zero_sub,neg_sub]

end
end HeatKernel.FirstFoot.CommonRay
