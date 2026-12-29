/-
The first variation formula in position and velocity variables, at every time on the geodesic.
-/
import PolarHeat.ConstantSpeed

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


/-- The boundary term in the first variation, including variations
of the starting point and zero-velocity geodesics. -/
theorem boundary :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ v : E × E, ∀ t : I,
      momentum g (U q t) (fderiv ℝ U q v t).1 =
        momentum g q v.1 + (t:ℝ) * fderiv ℝ (energy g) q v := by
  filter_upwards [H.regular,H.paths,H.tangents,H.energy_variation] with q hr hp hw hd v
  let P := U q ∘ clamp
  let W := fderiv ℝ U q v ∘ clamp
  let F := fun s : ℝ => momentum g (P s) (W s).1
  have h (s : I) : HasDerivWithinAt F (fderiv ℝ (energy g) q v) I (s:ℝ) := by
    have he : Regular g (P s).1 := by simpa [P] using hr s
    have ha := ((momentum_smooth (z := P s) he.1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivWithinAt (s:ℝ) (hp.2 s)
    rw [show P s = U q s by simp [P],euler_lagrange (hr s)] at ha
    have hb := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt
      (s:ℝ) ((hw v).2 s)
    have hh := ha.clm_apply hb
    rw [← hd s v,energy_split (hr s)]
    simpa only [F,P,W,Function.comp_apply,clamp_val,show ∀ w, ContinuousLinearMap.fst ℝ E E w = w.1 from fun _ => rfl,
      spray_projection (hr s).1 (hr s).2] using hh
  intro t
  have h0 : clamp 0 = 0 := clamp_val 0
  simpa only [F,P,W,Function.comp_apply,clamp_val,h0,hp.1,(hw v).1] using interval_affine h t

end GeodesicFamily
end
end PolarHeat.Geometry
