/-
The finite-time values realize the entire open interval between the two endpoint limits.
-/
import FirstFoot.SharpCompact

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

open Set

variable {m : ℕ} {y t : ℝ}

theorem continuous_coeff (m : ℕ) (ht : 0 < t) (y : ℝ) :
    ContinuousAt (fun s => Edge.coeff m s y 1) t := by
  have hh := (Mixed.rate_entry (Mixed.rowA m 0 y) ht 0).continuousAt.neg
  apply hh.congr
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [Pi.neg_apply,Mixed.rowA_zero m hs,neg_neg]

theorem continuous_value (m : ℕ) (ht : 0 < t) (y : ℝ) :
    ContinuousAt (fun s => Mixed.corrected m s y) t := by
  have ha : ContinuousAt (fun u : ℝ => exp (u*m/(m+1)*(y-1/(m:ℝ))^2)) t := by fun_prop
  have hb : ContinuousAt (fun u : ℝ => exp (u*(1+y)^2/(m+1))) t := by fun_prop
  exact ha.mul ((hb.mul (continuous_coeff m ht y)).div_const _)

theorem bijective {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ioi 0))
    (h : StrictAntiOn f (Ioi 0)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 b))
    (ht : Tendsto f atTop (𝓝 a)) : BijOn f (Ioi 0) (Ioo a b) := by
  refine ⟨?_,h.injOn,?_⟩
  · intro t ht'
    have hp : 0 < t := ht'
    have hh : 0 < t/2 := by positivity
    refine ⟨strict_end h ht hp, (h hh ht' (by linarith : t/2 < t)).trans_le ?_⟩
    apply ge_of_tendsto h0
    filter_upwards [Ioo_mem_nhdsGT hh] with s hs
    exact (h hs.1 hh hs.2).le
  intro r hr
  obtain ⟨s,hs,hs'⟩ := ((h0.eventually (lt_mem_nhds hr.2)).and self_mem_nhdsWithin).exists
  obtain ⟨t,ht,ht'⟩ := ((ht.eventually (gt_mem_nhds hr.1)).and (eventually_gt_atTop s)).exists
  have hsub : Icc s t ⊆ Ioi (0:ℝ) := fun _ hu => lt_of_lt_of_le (Set.mem_Ioi.mp hs') hu.1
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht'.le (hc.mono hsub)
    (show r ∈ Icc (f t) (f s) from ⟨le_of_lt ht,le_of_lt hs⟩)
  exact ⟨u,hsub hu,he⟩

end Sharp

end
end HeatKernel.FirstFoot
