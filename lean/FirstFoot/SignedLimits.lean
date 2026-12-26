/-
The signed integral is an improper limit with independent cutoffs. No global sign is assumed.
-/
import FirstFoot.SignedIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

variable {m j : ℕ} {D : ℝ}

theorem improper (hm : 0 < m) (hj : 0 < j) (hu : j ≤ m) (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun x : ℝ × ℝ => 2*(∫ t in x.1..x.2, loss hm hj hD t))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 (SliceLimit.deficit m j D)) := by
  have hf : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_fst
  have hg : Tendsto Prod.snd ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  have h0 := (SliceLimit.start_slope hj (by omega : 0 < m) hD.1 hD.2).comp hf
  have he := (SliceLimit.end_slope (by omega : 0 < m) hu hD.1 hD.2).comp hg
  have h := h0.sub he
  rw [zero_sub,neg_neg] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually self_mem_nhdsWithin,hg.eventually (eventually_gt_atTop (0:ℝ))]
    with x hx hy
  exact (finite hm hj hD hx hy).2.symm

theorem midpoint (hm : 0 < m) (hj : 0 < j) (hu : j ≤ m) :
    Tendsto (fun x : ℝ × ℝ => ∫ t in x.1..x.2,
      loss hm hj (show (1:ℝ)/2 ∈ Set.Ioo 0 1 by norm_num) t)
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 (2*(j:ℝ)-m)) := by
  have h := (improper hm hj hu (show (1:ℝ)/2 ∈ Set.Ioo 0 1 by norm_num)).div_const 2
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  convert h using 2
  rw [SliceLimit.deficit,mul_one_div,cos_pi_div_two]
  ring

end SignedChange

end
end HeatKernel.FirstFoot
