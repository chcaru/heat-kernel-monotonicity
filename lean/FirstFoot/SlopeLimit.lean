/-
The spatial log slope tends to zero uniformly in the winding label at each interior turn.
-/
import FirstFoot.SlopeProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {y : ℝ}

theorem uniform_limit (hm : 0 < m) (hy : 0 < y) (hu : y < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : ℤ, |angular m y j t| < ε := by
  have ha := Metric.tendsto_nhds.mp (bulk_limit m hy hu) (ε/2) (by positivity)
  filter_upwards [ha,Ioo_mem_nhdsGT (by positivity : (0:ℝ) < ε/6)] with t h ht
  intro j
  rw [angular_eq hm ht.1 hy hu]
  rw [Real.dist_eq] at h
  have he := abs_sub_le (adjusted m t y j) (bulk m y t) (offset m y)
  linarith only [he,h,ht.2,score_error hm ht.1 hy hu j]

theorem angular_limit (hm : 0 < m) (hy : 0 < y) (hu : y < 1) (j : ℤ) :
    Tendsto (angular m y j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_limit hm hy hu hε] with t h
  rw [Real.dist_eq,sub_zero]
  exact h j

theorem foot_limit (hm : 2 ≤ m) : Tendsto (Mixed.spatial m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨h0,h1⟩ := Mixed.foot_open hm
  rw [← angular_one]
  exact angular_limit (by omega) h0 h1 1

theorem spatial_neg (hm : 2 ≤ m) (h : StrictAntiOn (Mixed.spatial m) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : Mixed.spatial m t < 0 := by
  let u := t/2
  have hu : 0 < u := by unfold u; positivity
  have hh : u < t := by unfold u; linarith
  refine (h hu ht hh).trans_le ?_
  apply ge_of_tendsto (foot_limit hm)
  filter_upwards [Ioo_mem_nhdsGT hu] with s hs
  exact (h hs.1 hu hs.2).le

end SlopeLimit

end
end HeatKernel.FirstFoot
