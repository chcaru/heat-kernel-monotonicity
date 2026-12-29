/-
Energy and its first variation are constant in time along the local geodesic family.
-/
import PolarHeat.ConservedEnergy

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


lemma speed : ∀ᶠ q in 𝓝 (x,(0:E)), ∀ t : I, energy g (U q t) = energy g q := by
  filter_upwards [H.regular,H.paths] with q hr hp
  let F := energy g ∘ (U q ∘ clamp)
  have hd (s : I) : HasDerivWithinAt F 0 I (s:ℝ) := by
    have he : Regular g (((U q ∘ clamp) (s:ℝ)).1) := by simpa using hr s
    have hu := ((energy_smooth (z := (U q ∘ clamp) (s:ℝ)) he.1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivWithinAt (s:ℝ) (hp.2 s)
    rw [show (U q ∘ clamp) (s:ℝ) = U q s by simp,conserved (hr s)] at hu
    exact hu
  intro t
  have h := interval_affine hd t
  have h0 : clamp 0 = 0 := clamp_val 0
  simpa [F,h0,hp.1] using h

lemma energy_variation :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ t : I, ∀ v : E × E,
      fderiv ℝ (energy g) (U q t) (fderiv ℝ U q v t) = fderiv ℝ (energy g) q v := by
  filter_upwards [H.regular,H.smooth,H.speed.eventually_nhds] with q hr hs hh t v
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have hp := (ContinuousMap.evalCLM ℝ t (M := E × E)).hasFDerivAt.comp q hd
  have h1 := ((energy_smooth (z := U q t) (hr t).1).differentiableAt (by simp)).hasFDerivAt
  have he : (fun y => energy g (U y t)) =ᶠ[𝓝 q] energy g :=
    hh.mono fun _ hy => hy t
  exact DFunLike.congr_fun ((h1.comp q hp).congr_of_eventuallyEq he.symm).fderiv.symm v

end GeodesicFamily
end
end PolarHeat.Geometry
