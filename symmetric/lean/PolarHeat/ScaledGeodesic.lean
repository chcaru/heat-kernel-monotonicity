/-
Identify shorter shots with initial pieces of the same local geodesic.
-/
import PolarHeat.SprayUniqueness


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace GeodesicFamily

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

include H
omit [FiniteDimensional ℝ E] in
lemma solves_near {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 (x,(0:E)), (U q ∘ clamp) 0 = q ∧ solves g (U q ∘ clamp) ∧
      Set.MapsTo (U q ∘ clamp) I (ball (x,0) r) := by
  filter_upwards [H.paths,H.smooth.self_of_nhds.continuousAt.eventually
    (ball_mem_nhds (U (x,0)) hr)] with q hp hs
  refine ⟨by rw [Function.comp_apply,show clamp 0 = 0 from clamp_val 0,hp.1],?_,?_⟩
  · intro t ht
    let s : I := ⟨t,ht⟩
    rw [Function.comp_apply,show clamp t = s from clamp_val s]
    exact hp.2 s
  intro t _
  have hd := (ContinuousMap.dist_apply_le_dist (clamp t)).trans_lt hs
  rw [H.base] at hd
  exact hd

theorem slow_path :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ r ∈ I, U (slow r q) 1 = slow r (U q (clamp r)) := by
  have hg := H.regular.self_of_nhds 0
  rw [H.base] at hg
  obtain ⟨K,S,hS,hLip⟩ := ((spray_smooth (z := (x,(0:E))) hg.1 hg.2).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [H.solves_near hδ,shorten (H.solves_near hδ)] with q hq he r hr
  obtain ⟨hz,hf,hm⟩ := he r hr
  have h := solves.unique hLip hf (hq.2.1.scale hr)
    (fun _ ht => hb (hm ht)) (fun _ ht => hb ((shorter hr _).trans_lt
      (show dist _ _ < δ from hq.2.2 (unit_mul hr ht)))) (by rw [hz,mul_zero,hq.1])
  simpa only [Function.comp_apply,mul_one,show clamp 1 = 1 from clamp_val 1] using
    h (show (1:ℝ) ∈ I by simp)
end GeodesicFamily
end
end PolarHeat.Geometry
