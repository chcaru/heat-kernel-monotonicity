/-
Local trajectories supply continuously differentiable paths on the closed interval.
-/
import PolarHeat.GeodesicFamily

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace GeodesicFamily

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)


def line (U : E × E → C(I,E × E)) (q : E × E) (t : ℝ) := (U q (clamp t)).1

include H

omit [FiniteDimensional ℝ E] in
lemma velocity :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ t ∈ I,
      HasDerivWithinAt (line U q) (U q (clamp t)).2 I t := by
  filter_upwards [H.paths] with q hp t ht
  let s : I := ⟨t,ht⟩
  rw [show clamp t = s from clamp_val s]
  exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt
    t (hp.2 s)

omit [FiniteDimensional ℝ E] in
lemma regular_line :
    ∀ᶠ q in 𝓝 (x,(0:E)), ContDiffOn ℝ 1 (line U q) I := by
  filter_upwards [H.velocity] with q hq
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  exact ⟨fun t ht => (hq t ht).differentiableWithinAt,
    (extended (U q)).snd.continuousOn.congr fun t ht =>
      (hq t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)⟩

omit [FiniteDimensional ℝ E] in
lemma inside {S : Set E} (h : S ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 (x,(0:E)), Set.MapsTo (line U q) I S := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [H.smooth.self_of_nhds.continuousAt.eventually
    (ball_mem_nhds (U (x,0)) hδ)] with q hq t _
  apply hh
  rw [mem_ball,dist_eq_norm]
  rw [dist_eq_norm] at hq
  have hv := ((U q - U (x,0)).norm_coe_le_norm (clamp t)).trans_lt hq
  rw [H.base] at hv
  exact (norm_fst_le ((U q - ContinuousMap.const I (x,(0:E))) (clamp t))).trans_lt hv

end GeodesicFamily
end
end PolarHeat.Geometry
