/-
Uniform slope control up to the projection, then the exact long-time ratio.
-/
import FirstFoot.SharpIntegral
import FirstFoot.SlopeSmooth

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

open Set

variable {m : ℕ} {a b t y : ℝ}

theorem slope_continuous (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    ContinuousAt (fun z => Mixed.slope m z t) y := by
  have ha : ContinuousAt (fun z : ℝ => 2*t*z) y := by fun_prop
  have hb : ContinuousAt (fun z : ℝ => (m:ℝ)*(cos (π*z)*π / sin (π*z))) y := by
    have hn := (Mixed.sine hy hu).ne'
    fun_prop (disch := assumption)
  apply ((ha.add (SlopeLimit.score_continuous hm ht hy hu)).sub hb).congr
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z hz hz'
  exact (Mixed.corrected_deriv hm ht hz hz').deriv.symm

theorem uniform_zero (hm : 0 < m) (ha : 0 < a) (hb : b < 1)
    (h : ∀ z ∈ Icc a b, StrictAntiOn (Mixed.slope m z) (Ioi 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ Icc a b, |Mixed.slope m z s| < ε := by
  let U (s : Ioi (0:ℝ)) := interior {z | z ∈ Icc a b → -ε < Mixed.slope m z s}
  have hU : Icc a b ⊆ ⋃ s, U s := by
    intro z hz
    have hz0 := ha.trans_le hz.1
    have hz1 := hz.2.trans_lt hb
    have he := (SlopeLimit.corrected_limit hm hz0 hz1).eventually (lt_mem_nhds (neg_lt_zero.mpr hε))
    obtain ⟨s,hs,hs'⟩ := (he.and self_mem_nhdsWithin).exists
    refine mem_iUnion.mpr ⟨⟨s,hs'⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hh := (slope_continuous hm hs' hz0 hz1).eventually (lt_mem_nhds hs)
    exact mem_of_superset hh fun _ hu _ => hu
  have hd : Directed (· ⊆ ·) U := by
    intro s t
    have hf (r q : Ioi (0:ℝ)) (hr : q ≤ r) : U r ⊆ U q := by
      apply interior_mono
      intro z hz hz'
      exact (hz hz').trans_le ((h z hz').antitoneOn q.property r.property hr)
    exact ⟨min s t,hf _ _ (min_le_left _ _),hf _ _ (min_le_right _ _)⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_directed_cover U (fun _ => isOpen_interior) hU hd
  filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp s.property)] with u hu
  intro z hz
  have hlo : -ε < Mixed.slope m z s := interior_subset (hs hz) hz
  have hhi := SlopeLimit.corrected_neg hm (ha.trans_le hz.1) (hz.2.trans_lt hb) (h z hz) hu.1
  exact abs_lt.mpr ⟨hlo.trans (h z hz hu.1 s.property hu.2),hhi.trans hε⟩

theorem ratio_zero (hm : 0 < m) (ha : 0 < a) (hb : b < 1) (hab : a < b)
    (h : ∀ z ∈ Icc a b, StrictAntiOn (Mixed.slope m z) (Ioi 0)) :
    Tendsto (fun t => Mixed.corrected m t b / Mixed.corrected m t a) (𝓝[>] 0) (𝓝 1) := by
  let f (s z : ℝ) := log (Mixed.corrected m s z)
  have he : Tendsto (fun s => (f s b - f s a)/(b-a)) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_zero hm ha hb h hε,self_mem_nhdsWithin] with s hu hs
    have hd (z : ℝ) (hz : z ∈ Icc a b) : HasDerivAt (f s) (Mixed.slope m z s) z :=
      Mixed.log_slope hm hs (ha.trans_le hz.1) (hz.2.trans_lt hb)
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (f s) (fun z => Mixed.slope m z s) hab
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    rw [Real.dist_eq,sub_zero,← he]
    exact hu z (Ioo_subset_Icc_self hz)
  have hh := (he.mul_const (b-a)).rexp
  rw [zero_mul,exp_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 := Mixed.corrected_pos hm hs ha (hab.trans hb)
  have h2 := Mixed.corrected_pos hm hs (ha.trans hab) hb
  unfold f
  rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne',← Real.log_div h2.ne' h1.ne',
    Real.exp_log (div_pos h2 h1)]

end Sharp

end
end HeatKernel.FirstFoot
