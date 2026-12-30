/-
A one-sided germ in a symmetric space determines the whole geodesic.
-/
import PolarHeat.GeodesicReflection

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X] {γ δ : ℝ → X} {d e : ℝ}

theorem Geodesic.determined (hg : Geodesic d γ) (hf : Geodesic e δ)
    (S : Symmetries X) (h₀ : γ 0 = δ 0) (he : γ =ᶠ[𝓝[>] 0] δ) : γ = δ := by
  have hd := hg.speed_unique hf h₀ he
  subst e
  have hp : ∀ᶠ u in 𝓝 (0:ℝ), 0 < u → γ u = δ u :=
    eventually_nhdsWithin_iff.mp he
  have h : γ =ᶠ[𝓝 0] δ := by
    have hn := continuous_neg.tendsto (0:ℝ)
    rw [neg_zero] at hn
    filter_upwards [hp,hn.eventually (hp.and ((hg.reflect S).and (hf.reflect S)))]
      with u hu hv
    rcases lt_trichotomy 0 u with h|h|h
    · exact hu h
    · rwa [← h]
    simpa only [hv.1 (neg_pos.mpr h),h₀,neg_neg,hv.2.2] using hv.2.1.symm
  funext a
  have ht : Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_id.mul continuous_const : Continuous fun t => t*a).continuousAt
      |>.tendsto (x := (0:ℝ)) |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using (hg.rescale a).continue (hf.rescale a) S (by simp [h₀]) (ht.eventually h)
end
end PolarHeat.Riemann
