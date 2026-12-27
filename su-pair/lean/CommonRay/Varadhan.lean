/-
The pointwise short-time law at every pair, including the cut locus.
Every fixed comparison of two distinct radii is ordered correctly for
all sufficiently small positive times. No genericity of a ray is used.
-/
import CommonRay.Midpoint
import MetricHeat

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Geometric MetricHeat
variable {d : ℕ} {B : Fin d → Mat n}

theorem varadhan (hn : 0 < n) (h : Axes B) (a b : SU n) :
    Tendsto (fun t => -4*t * log (heat t a b)) (𝓝[>] 0) (𝓝 ((h.space.dist a b)^2)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin,(upper_rate hn h a b hc).eventually
      (gt_mem_nhds zero_lt_one)] with t ht he
    have ht' : 0 < t := ht
    have hp := heat_pos hn ht' a b
    have hh := log_neg (mul_pos (zoom_pos c t) hp) he
    rw [log_mul (zoom_pos _ _).ne' hp.ne',zoom,log_exp] at hh
    have hv := (div_lt_iff₀ (by positivity : 0 < 4*t)).mp
      (show c / (4*t) < -log (heat t a b) by linarith)
    linarith
  intro c hc
  filter_upwards [self_mem_nhdsWithin,(lower_rate hn h a b hc).eventually
    (eventually_gt_atTop 1)] with t ht he
  have ht' : 0 < t := ht
  have hp := heat_pos hn ht' a b
  have hh := log_pos he
  rw [log_mul (zoom_pos _ _).ne' hp.ne',zoom,log_exp] at hh
  have hv := (lt_div_iff₀ (by positivity : 0 < 4*t)).mp
    (show -log (heat t a b) < c / (4*t) by linarith)
  linarith

theorem earlier (hn : 0 < n) (h : Axes B) (a x y : SU n)
    (hd : h.space.dist a x < h.space.dist a y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heat t a y < heat t a x := by
  letI := h.space.toPseudoMetricSpace
  have hx : 0 ≤ h.space.dist a x := dist_nonneg
  obtain ⟨c,hc,hc'⟩ := exists_between (pow_lt_pow_left₀ hd hx (by norm_num : (2:ℕ) ≠ 0))
  filter_upwards [(upper_rate hn h a y hc').eventually (gt_mem_nhds zero_lt_one),
    (lower_rate hn h a x hc).eventually (eventually_gt_atTop 1)] with t hy hh
  exact lt_of_mul_lt_mul_left (hy.trans hh) (zoom_pos _ _).le

theorem ordered_pair (hn : 0 < n) (h : Axes B) (a : SU n) {γ : ℝ → SU n} {R : ℝ}
    (h0 : γ 0 = a) (hg : h.Segment γ R) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heat t a (γ s) < heat t a (γ r) := by
  letI := h.space.toPseudoMetricSpace
  letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
  have hR := hr.trans (hrs.le.trans hs)
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 R) : h.space.dist a (γ x) = x := by
    have he := hg.2.dist_eq (⟨0,le_rfl,hR⟩ : Set.Icc (0:ℝ) R) ⟨x,hx⟩
    change dist (γ 0) (γ x) = dist (⟨0,le_rfl,hR⟩ : Set.Icc (0:ℝ) R) ⟨x,hx⟩ at he
    rw [h0,Subtype.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hx.1] at he
    exact he
  apply earlier hn h a
  rw [hd r ⟨hr,hrs.le.trans hs⟩,hd s ⟨hr.trans hrs.le,hs⟩]
  exact hrs

end
end HeatKernel.FirstFoot.CommonRay
