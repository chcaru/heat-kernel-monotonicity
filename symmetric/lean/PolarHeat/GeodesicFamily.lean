/-
Local existence of smooth geodesic families and their variations for a smooth positive metric.
-/
import PolarHeat.FlowTimes
import PolarHeat.ExtendSmooth
import PolarHeat.SprayRest

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


/-- A smooth positive metric near the base point. -/
def Regular (g : E → Form E) (x : E) := ContDiffAt ℝ ∞ g x ∧ Positive (g x)

/-- Local geodesic family in position-velocity coordinates. The fields include
the variational equation in every initial direction, with endpoint data. -/
structure GeodesicFamily (g : E → Form E) (a : E) (U : E × E → C(I,E × E)) : Prop where
  base : U (a,0) = ContinuousMap.const I (a,0)
  smooth : ∀ᶠ q in 𝓝 (a, (0:E)), ContDiffAt ℝ ∞ U q
  regular : ∀ᶠ q in 𝓝 (a, (0:E)), ∀ t, Regular g (U q t).1
  paths : ∀ᶠ q in 𝓝 (a, (0:E)), U q 0 = q ∧
    ∀ t : I, HasDerivWithinAt (U q ∘ clamp) (spray g (U q t)) I (t:ℝ)
  tangents : ∀ᶠ q in 𝓝 (a, (0:E)), ∀ v, fderiv ℝ U q v 0 = v ∧ ∀ t : I,
    HasDerivWithinAt (fderiv ℝ U q v ∘ clamp)
      (fderiv ℝ (spray g) (U q t) (fderiv ℝ U q v t)) I (t:ℝ)
  initial : ∀ v t, fderiv ℝ U (a,0) v t = v + (t:ℝ) • restMap v

theorem geodesic_family (h : ∀ᶠ y in 𝓝 x, Regular g y) :
    ∃ U, GeodesicFamily g x U := by
  have hs : ∀ᶠ q in 𝓝 (x,(0:E)), Regular g q.1 := continuousAt_fst.eventually h
  obtain ⟨f,hf,he⟩ := extend (hs.mono fun q hq => spray_smooth hq.1 hq.2)
  have hd := (spray_deriv h.self_of_nhds.1 h.self_of_nhds.2).congr_of_eventuallyEq he
  obtain ⟨U,H⟩ := flow_exists hf (he.eq_of_nhds.trans (spray_zero g x)) hd rest_nil
  refine ⟨U,H.base,H.smooth,H.tube hs,?_,?_,H.initial_derivative hf hd rest_nil⟩
  · filter_upwards [H.tube he,H.paths hf.continuous] with q hq hp
    refine ⟨hp.1,fun t => ?_⟩
    rw [← hq t]
    exact hp.2 t
  · filter_upwards [H.tube (he.fderiv (𝕜 := ℝ)),H.tangents hf] with q hq ht v
    refine ⟨(ht v).1,fun t => ?_⟩
    rw [← hq t]
    exact (ht v).2 t

end
end PolarHeat.Geometry
