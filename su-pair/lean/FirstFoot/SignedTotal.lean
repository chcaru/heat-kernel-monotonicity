/-
The exact total for any two indices no farther than m. Every positive cutoff already gives a strict inequality.
-/
import FirstFoot.SignedContrast

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open SlopeLimit

variable {m j k : ℕ} {D T : ℝ}

theorem total_gap (m j k : ℕ) (hD : D ∈ Ioo (0:ℝ) 1) :
    (SliceLimit.deficit m k D - SliceLimit.deficit m j D)/2 =
      (k-j:ℝ)/(2*D*(1-D)) := by
  have h0 := hD.1.ne'
  have h1 := (sub_pos.mpr hD.2).ne'
  rw [SliceLimit.deficit,SliceLimit.deficit]
  field_simp
  ring

theorem accumulated_end (hm : 0 < m) (hj : j ≤ m) (hk : k ≤ m) (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (accumulated m j k D) atTop (𝓝 ((k-j:ℝ)/(2*D*(1-D)))) := by
  have h := ((SliceLimit.end_slope hm hj hD.1 hD.2).sub
    (SliceLimit.end_slope hm hk hD.1 hD.2)).div_const 2
  rw [neg_sub_neg,total_gap m j k hD] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (slope_gap hm j k ht hD).symm

theorem total_contrast (hm : 0 < m) (hj : 0 < j) (hk : 0 < k) (hj' : j ≤ m) (hk' : k ≤ m)
    (hD : D ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun x : ℝ × ℝ => ∫ t in x.1..x.2, contrast hm hj hk hD t)
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 ((k-j:ℝ)/(2*D*(1-D)))) := by
  have hf : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝[>] (0:ℝ)) := tendsto_fst
  have hg : Tendsto Prod.snd ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  have h := ((accumulated_end (by omega) hj' hk' hD).comp hg).sub
    ((accumulated_limit (show 0 < m by omega) hj hk hD).comp hf)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually self_mem_nhdsWithin,hg.eventually (eventually_gt_atTop (0:ℝ))]
    with x hx hy
  exact (contrast_finite hm hj hk hD hx hy).symm

theorem accumulated_pos (hm : 0 < m) {i l : ℤ} (hil : i < l) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) :
    0 < accumulated m i l D T := by
  have h : (0:ℝ) < l-i := sub_pos.mpr (by exact_mod_cast hil)
  exact div_pos (lt_of_lt_of_le (mul_pos h (rate_pos (Nat.succ_pos _) ht))
    (SlopeLimit.level_bound hm ht hD.1 hD.2 hil)) (by norm_num)

end SignedChange

end
end HeatKernel.FirstFoot
