/-
An arbitrary nearest zero to the tangent predictor has the required derivative.
-/
import FirstFoot.ZeroLines

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {f : ℝ → ℝ → ℝ} {t x v a u : ℝ}

theorem predictor {g : ℝ → ℝ} (ht : 0 < t)
    (hf : f t x = 0) (ha : a ≠ 0) (hv : u+v*a = 0)
    (hd : ∀ b, HasDerivAt (fun s => f s (ray t x b s)) (u+b*a) t)
    (hc : ∀ s, 0 < s → Continuous (f s))
    (hg : ∀ s, 0 < s → ∀ z, f s z = 0 → |g s-ray t x v s| ≤ |z-ray t x v s|) :
    g t = x ∧ HasDerivAt g v t := by
  have he : g t = x := by
    have hh := hg t ht x hf
    rwa [ray_self,sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hh
  refine ⟨he,hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr ?_)⟩
  intro ε hε
  filter_upwards [bracket_line hf ha hv hd (half_pos hε),
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hp hn
  obtain ⟨z,hz,hz'⟩ := close_zero (hc s hp) (half_pos hε) hs
  have hh := (hg s hp z hz).trans hz'
  have hk : s-t ≠ 0 := sub_ne_zero.mpr hn
  rw [Real.dist_eq,slope_def_field,he,div_sub' hk,abs_div,div_lt_iff₀ (abs_pos.mpr hk)]
  rw [show g s-x-(s-t)*v = g s-ray t x v s by unfold ray; ring]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.mpr hk))

variable {n : ℕ}

def speed (f : Heat n) (t x : ℝ) := -(f.wr.K t x).a / f.slope t x

theorem heat_predict {p : Heat n} (ht : 0 < t) (hp : p.eval t x = 0)
    (hn : p.slope t x ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ s, 0 < s → ∀ z, p.eval s z = 0 →
      |g s-ray t x (speed p t x) s| ≤ |z-ray t x (speed p t x) s|) :
    g t = x ∧ HasDerivAt g (speed p t x) t := by
  apply predictor ht hp hn (u := (p.wr.K t x).a) _ _ _ hg
  · rw [speed,div_mul_cancel₀ _ hn,add_neg_cancel]
  · intro b
    have hh := (p.wr.chain ht (ray_deriv t x b)).a
    rw [ray_self] at hh
    exact hh
  · exact fun s hs => continuous_iff_continuousAt.mpr fun z => (p.derivative hs z).continuousAt

end ThetaRows

end
end HeatKernel.FirstFoot
