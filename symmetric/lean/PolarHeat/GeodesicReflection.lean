/-
Rescaling, local reflection, and speed uniqueness for metric geodesics.
-/
import PolarHeat.GeodesicSteps

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X] {γ δ : ℝ → X} {d e : ℝ}

theorem Geodesic.rescale (hg : Geodesic d γ) (a : ℝ) :
    Geodesic (|a| * d) (fun t => γ (t*a)) := by
  intro t
  obtain ⟨r,hr,h⟩ := hg (t*a)
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp
    ((continuous_id.mul continuous_const : Continuous fun y => y*a).continuousAt
      (ball_mem_nhds (t*a) hr))
  refine ⟨s,hs,fun u hu v hv => ?_⟩
  rw [h (u*a) (hb hu) (v*a) (hb hv),← sub_mul,abs_mul,mul_assoc]

theorem Geodesic.reflect (hg : Geodesic d γ) (S : Symmetries X) :
    ∀ᶠ u : ℝ in 𝓝 0, S.flip (γ 0) (γ u) = γ (-u) := by
  obtain ⟨r,hr,h⟩ := hg 0
  have h₀ := mem_ball_self hr (x := (0 : ℝ))
  have hc : Continuous (fun u : ℝ => 2 * (|u| * d)) := by fun_prop
  filter_upwards [ball_mem_nhds (0:ℝ) hr, (continuous_neg.tendsto (0:ℝ)).eventually
    (by rw [neg_zero]; exact (show ∀ᶠ v in 𝓝 (0:ℝ), v ∈ ball (0:ℝ) r from ball_mem_nhds 0 hr)),
    (hc.tendsto 0).eventually (gt_mem_nhds (show 2 * (|(0:ℝ)| * d) < S.r by
      simpa using S.positive))] with u hu hv he
  apply S.reverse
  · simpa [h _ h₀ _ hu] using he
  · rw [h _ h₀ _ hv,h _ h₀ _ hu]; simp
  rw [h _ h₀ _ hu,h _ hu _ hv,zero_sub,abs_neg,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos two_pos]
  ring

theorem Geodesic.speed_unique (hg : Geodesic d γ) (hf : Geodesic e δ)
    (h₀ : γ 0 = δ 0) (he : γ =ᶠ[𝓝[>] 0] δ) : d = e := by
  obtain ⟨r,hr,h⟩ := hg 0
  obtain ⟨s,hs,g⟩ := hf 0
  obtain ⟨t,ht,hu,hv⟩ := (he.and ((eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hr))).and
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hs)))).exists
  have heq := h _ (mem_ball_self hr) _ hu.2
  rw [h₀,ht,g _ (mem_ball_self hs) _ hv] at heq
  exact mul_left_cancel₀ (by simpa using (show 0 < t from hu.1).ne') heq.symm
end
end PolarHeat.Riemann
