/-
The Gauss lemma in local coordinates, including variation of the center.
-/
import PolarHeat.ScaledGeodesic
import PolarHeat.EndpointChart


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

theorem radial_derivative :
    ∀ᶠ q in 𝓝 (x,(0:E)), (fderiv ℝ U q (0,q.2) 1).1 = (U q 1).2 := by
  filter_upwards [H.slow_path,H.smooth,H.velocity] with q h hs hd
  have he : slow 1 q = q := Prod.ext rfl (one_smul ℝ q.2)
  have hr : HasDerivAt (fun r => slow r q) (0,q.2) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • q.2) q.2 1 := by
      simpa using (hasDerivAt_id' (1:ℝ)).smul_const q.2
    exact (hasDerivAt_const (1:ℝ) q.1).prodMk hl
  have ht := ((endpoints_smooth hs).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt (endpoints U) (fderiv ℝ (endpoints U) q) (slow 1 q) := he.symm ▸ ht
  have ha := (hu.snd.comp_hasDerivAt 1 hr).hasDerivWithinAt (s := I)
  simp only [ContinuousLinearMap.comp_apply,endpoints_d hs] at ha
  have hb := hd 1 (by simp)
  rw [show clamp 1 = 1 from clamp_val 1] at hb
  exact UniqueDiffWithinAt.eq_deriv I (uniqueDiffOn_Icc zero_lt_one 1 (by simp)) ha
    (hb.congr (fun t h₁ => (congrArg Prod.fst (h t h₁)).trans rfl)
      ((congrArg Prod.fst (h 1 (by simp))).trans rfl))

theorem radial_metric :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ w, g (U q 1).1 (fderiv ℝ U q (0,q.2) 1).1
      (fderiv ℝ U q (0,w) 1).1 = g q.1 q.2 w := by
  filter_upwards [H.radial_derivative,H.boundary,H.paths,H.regular] with q he hh hp hr w
  have h := hh (0,w) 1
  have hy := hr 0
  rw [hp.1] at hy
  rw [energy_split hy] at h
  rw [he]
  simpa only [momentum,map_zero,zero_add,show ((1:I) : ℝ) = 1 from rfl,one_mul] using h
end GeodesicFamily
end
end PolarHeat.Geometry
