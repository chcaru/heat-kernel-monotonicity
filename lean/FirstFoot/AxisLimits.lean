/-
Endpoint ratios of the reflected centers.
-/
import FirstFoot.AxisConvex

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open Set
variable {n edge : ℕ} (m : Motion n edge) {a i j : ℤ} {T : ℝ}

theorem ratio_zero (a i : ℤ) :
    Tendsto (fun t => pairCenter (m.X t) a i/t) (𝓝[>] 0)
      (𝓝 (pairCenter (m.v 0) a i)) := by
  have hc : ContinuousOn (fun t => pairCenter (m.v t) a i) (Ici 0) :=
    ((m.cont_v i).add (m.cont_v (a-i))).div_const _
  have hl := (hc 0 self_mem_Ici).mono_of_mem_nhdsWithin
    (show Ici (0:ℝ) ∈ 𝓝[>] 0 from mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self)
  have hz : pairCenter (m.X 0) a i = 0 := by simp [pairCenter,m.zero]
  intro s hs
  have h := hl.preimage_mem_nhdsWithin hs
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  rw [Filter.mem_map]
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hε)] with t ht ht'
  obtain ⟨u,hu,hv⟩ := exists_hasDerivAt_eq_slope _
    (fun t => pairCenter (m.v t) a i)
    (show 0 < t from ht) ((m.continuous_center _ _).mono Icc_subset_Ici_self)
    (fun t h => m.velocity_center _ _ t h.1)
  rw [hz,sub_zero,sub_zero] at hv
  change pairCenter (m.X t) a i / t ∈ s
  rw [← hv]
  exact he ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hu.1] using
    (hu.2.trans (show t < ε from ht')),hu.1⟩

end Motion

end
end HeatKernel.FirstFoot
