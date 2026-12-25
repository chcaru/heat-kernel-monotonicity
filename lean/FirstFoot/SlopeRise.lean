/-
The determinant profile has positive dilation derivative just to the left of the foot.
-/
import FirstFoot.SlopeSmooth

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ}

def spatialAt (m : ℕ) (t y : ℝ) := deriv (fun u => log (Mixed.profile m t u)) y

theorem spatialAt_continuous (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    ContinuousAt (spatialAt m t) y := by
  have ha : ContinuousAt (fun z : ℝ => 2*t*(1+z)/(m+1)) y := by fun_prop
  have hb : ContinuousAt (fun z : ℝ => (m:ℝ)*(cos (π*z)*π / sin (π*z))) y := by
    have hn := (Mixed.sine hy hu).ne'
    fun_prop (disch := assumption)
  apply ((ha.add (score_continuous hm ht hy hu)).sub hb).congr
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z hz hz'
  exact (Mixed.profile_deriv hm ht hz hz').deriv.symm

theorem profile_slope (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (Mixed.profile m t) (Mixed.profile m t y * spatialAt m t y) y := by
  have hd := (Mixed.profile_deriv hm ht hy hu).differentiableAt.hasDerivAt.exp
  rw [exp_log (Mixed.positive hm ht hy hu)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z hz hz'
  exact (exp_log (Mixed.positive hm ht hz hz')).symm

theorem rising (hm : 2 ≤ m) (ht : 0 < t) (h : Mixed.spatial m t < 0) :
    ∀ᶠ y in 𝓝[<] (foot (m+1)), 0 < y ∧ y < foot (m+1) ∧
      0 < (y - foot (m+1)) * deriv (Mixed.profile m t) y := by
  have hm' : 0 < m := by omega
  obtain ⟨h0,h1⟩ := Mixed.foot_open hm
  have hd := spatialAt_continuous hm' ht h0 h1
  have he : ∀ᶠ y in 𝓝 (foot (m+1)), spatialAt m t y < 0 := hd.eventually (gt_mem_nhds h)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT h0] with z hz hZ
  have hu := hZ.2.trans h1
  refine ⟨hZ.1,hZ.2,?_⟩
  rw [(profile_slope hm' ht hZ.1 hu).deriv]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hZ.2)
    (mul_neg_of_pos_of_neg (Mixed.positive hm' ht hZ.1 hu) hz)

end SlopeLimit

end
end HeatKernel.FirstFoot
