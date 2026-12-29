/-
Control near a flat by orthogonal projection and a quantitative contraction estimate.
-/
import PolarHeat.StableAxes

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame
variable {v : V}

namespace RadialMetric
variable (D : RadialMetric R T)

lemma axis_approx (hv : D.Stable v) :
    ∀ᶠ w in 𝓝 (0:D.J.E), ∃ u : V, ‖u - v‖ ≤ ‖w‖ ∧
      dist (D.endpoint (D.J.axis v + w)) (T.chart u) ≤
        2 * ‖w - D.J.axis.toLinearMap.range.starProjection w‖ := by
  obtain ⟨ρ,hρ,h⟩ := hv
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:D.J.E) hr,Metric.ball_mem_nhds (0:D.J.E) hρ]
    with w hw hw'
  rw [mem_ball,dist_zero_right] at hw hw'
  let P := D.J.axis.toLinearMap.range
  obtain ⟨a,ha⟩ := P.starProjection_apply_mem w
  change D.J.axis a = P.starProjection w at ha
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection w P
  rw [Submodule.starProjection_orthogonal_val] at he
  have hn : ‖v+a-v‖ ≤ ‖w‖ := by
    rw [add_sub_cancel_left,← D.J.axis.norm_map a,ha]
    nlinarith [norm_nonneg w,sq_nonneg ‖w - P.starProjection w‖]
  have hu' := hu (y := v+a) (by rw [dist_eq_norm]; exact hn.trans_lt hw)
  have e : D.J.axis v + w - D.J.axis (v+a) = w - P.starProjection w := by
    rw [map_add,ha,add_sub_add_left_eq_sub]
  refine ⟨v+a,hn,?_⟩
  have h' : ‖w - P.starProjection w‖ ≤ ‖w‖ := by
    nlinarith [norm_nonneg w,sq_nonneg ‖P.starProjection w‖]
  simpa only [e] using hu' (D.J.axis v + w) (by rw [e]; exact h'.trans_lt hw')

lemma contract_numbers {g d c ε A B p z j k : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/2) (he : g ≤ c * ε^2 / 16)
    (hd : 0 < d) (hc : 0 < c) (ha : 0 ≤ A) (hz : 0 ≤ z)
    (hl : d*z ≤ j) (hf : c*p^2 ≤ j - k)
    (h1 : |A^2 - j| ≤ d*g/8*z) (h2 : |B^2 - 4*k| ≤ 4*(d*g/8*z))
    (hp : ε*A < 2*p) (hε : 0 < ε) : B ≤ 2*(1-g)*A := by
  have h3 : d*z ≤ 2*A^2 := by
    nlinarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_right hg' (mul_nonneg hd.le hz)]
  have h4 : (ε*A)^2 ≤ (2*p)^2 := pow_le_pow_left₀ (mul_nonneg hε.le ha) hp.le _
  have h5 : B^2 ≤ (2*(1-g)*A)^2 := by
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).2,
      mul_le_mul_of_nonneg_left h3 hg.le,mul_le_mul_of_nonneg_left h4 hc.le,
      mul_le_mul_of_nonneg_right he (sq_nonneg A),sq_nonneg (g*A),mul_nonneg hg.le (sq_nonneg A)]
  exact le_of_sq_le_sq h5 (by have := sub_nonneg.mpr (le_trans hg' (by norm_num : (1:ℝ)/2 ≤ 1))
                              positivity)
end RadialMetric
end
end PolarHeat
