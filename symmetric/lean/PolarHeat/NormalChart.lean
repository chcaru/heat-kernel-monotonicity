/-
Initial data as smooth functions of both endpoints, including the diagonal.
-/
import PolarHeat.EndpointChart

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


structure Normal (g : E → Form E) (a : E) (U : E × E → C(I,E × E)) (L : E × E → E × E)
    : Prop where
  family : GeodesicFamily g a U
  inv : LocalInverse (endpoints U) L (a,0)

theorem normal_exists (h : ∀ᶠ y in 𝓝 x, Regular g y) :
    ∃ U L, Normal g x U L := by
  obtain ⟨U,H⟩ := geodesic_family h
  obtain ⟨L,H'⟩ := H.invert
  exact ⟨U,L,H,H'⟩

def cost (g : E → Form E) (L : E × E → E × E) := energy g ∘ L


namespace Normal

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} (H : Normal g x U L)
include H


omit [FiniteDimensional ℝ E]

lemma base : L (x,x) = (x,0) := H.family.at_rest ▸ H.inv.left.self_of_nhds

lemma smooth : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p := by
  rw [← H.family.at_rest]
  exact H.inv.regular

lemma small : Tendsto L (𝓝 (x,x)) (𝓝 (x,0)) := by
  have h := H.smooth.self_of_nhds.continuousAt.tendsto
  rw [H.base] at h
  exact h

lemma endpoints_eq : ∀ᶠ p in 𝓝 (x,x), endpoints U (L p) = p := by
  rw [← H.family.at_rest]; exact H.inv.right

lemma variation :
    ∀ᶠ p in 𝓝 (x,x), ∀ w : E × E,
      ((fderiv ℝ L p w).1, (fderiv ℝ U (L p) (fderiv ℝ L p w) 1).1) = w := by
  filter_upwards [H.small.eventually H.family.smooth,H.smooth,
    H.endpoints_eq.eventually_nhds] with p hu hl hi w
  have hd := ((endpoints_smooth hu).differentiableAt (by simp)).hasFDerivAt.comp p
    (hl.differentiableAt (by simp)).hasFDerivAt
  have he := (hd.congr_of_eventuallyEq (show id =ᶠ[𝓝 p] (endpoints U) ∘ L from
    EventuallyEq.symm hi)).unique (hasFDerivAt_id p)
  have hh := DFunLike.congr_fun he w
  rw [ContinuousLinearMap.comp_apply,endpoints_d hu] at hh
  exact hh

end Normal
end
end PolarHeat.Geometry
