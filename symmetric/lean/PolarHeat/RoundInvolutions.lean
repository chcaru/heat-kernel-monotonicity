/-
Verify the differential of each global point reflection at its center.
-/
import PolarHeat.RoundDistance
import PolarHeat.RoundMotionMap
import PolarHeat.IsometrySmooth

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Projection r ρ p)

variable [Nonempty (UnitVec F)]

omit [FiniteDimensional ℝ F] [Nonempty (UnitVec F)] in
lemma chart_motion (x : X) : letI := s.atlasFor h
    (chartAt (Two F) (h.motion (rep h x) x) ∘ h.motion (rep h x) ∘
      (chartAt (Two F) x).symm) = fun v => -v := by
  letI := s.atlasFor h
  rw [h.motion_center]
  funext v
  change s.patch h (rep h x) (h.motion (rep h x) (p (s.pair r ρ (rep h x) v))) = -v
  rw [h.motion_p,s.flip_pair,s.patch_left]

theorem symmetries : letI := s.atlasFor h
    GloballySymmetric (Two F) X := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  haveI := (s.speeds h).smooth_tensor
  haveI := s.distance h
  intro x
  let e := h.motion (rep h x)
  have he : ContMDiff 𝓘(ℝ,Two F) 𝓘(ℝ,Two F) ∞ e := isometry_smooth e
  refine ⟨e,h.motion_center x,h.involutive _,he,fun v => ?_⟩
  rw [mfderiv,if_pos ((he x).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (chartAt (Two F) (e x) ∘ e ∘ (chartAt (Two F) x).symm)
    (chartAt (Two F) x x) v = _
  have hi : fderiv ℝ (fun z : Two F => -z) (chartAt (Two F) x x) = -(ContinuousLinearMap.id ℝ _) :=
    (hasFDerivAt_id _).neg.fderiv
  rw [s.chart_motion h x,hi]
  rfl
end Frames
end
end PolarHeat.Round
