/-
The limiting integral between arbitrary labels after removing all complete periods.
-/
import FirstFoot.IntegerContrast

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem center_integrable (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ)
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (centeredLoss hm hD j) volume a b :=
  (finiteZ hm hD j ha hb).1.sub intervalIntegrable_const

theorem contrast_totalZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j k : ℤ) :
    Tendsto (fun x : ℝ × ℝ => ∫ t in x.1..x.2,
      contrastZ hm hD j k t - ((turn m k:ℝ)-turn m j))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop)
      (𝓝 (((residue m k:ℝ)-residue m j)/(2*D*(1-D)))) := by
  have h := ((totalZ hm hD k).sub (totalZ hm hD j)).div_const 2
  rw [total_gap m _ _ hD] at h
  refine h.congr' ?_
  have hf : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝[>] (0:ℝ)) := tendsto_fst
  have hg : Tendsto Prod.snd ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  filter_upwards [hf.eventually self_mem_nhdsWithin,hg.eventually (eventually_gt_atTop (0:ℝ))]
    with x hx hy
  rw [show (fun t => contrastZ hm hD j k t - ((turn m k:ℝ)-turn m j)) =
    fun t => centeredLoss hm hD k t - centeredLoss hm hD j t by
      funext t
      unfold centeredLoss contrastZ
      ring,intervalIntegral.integral_sub (center_integrable hm hD k hx hy)
        (center_integrable hm hD j hx hy)]
  ring

end SignedChange

end
end HeatKernel.FirstFoot
