/-
Joint regularity of ray integrals and the radial primitive in a varying family.
-/
import PolarHeat.VerticalSmooth
import PolarHeat.TransportPrimitive

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped unitInterval
open MeasureTheory
namespace Family

variable {f : E → E → F}

variable [CompleteSpace F]

theorem weighted (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun q : E × E => moment n (f q.1) q.2) := by
  have hh := (ContinuousMap.evalCLM ℝ (1:I) (M := F)).contDiff.comp
    (integrate.contDiff.comp ((act (timePower F n)).contDiff.comp
    ((post_smooth hf).comp partialRamp.contDiff)))
  have he : (fun q : E × E => moment n (f q.1) q.2) =
      (ContinuousMap.evalCLM ℝ (1:I) (M := F)) ∘ (integrate ∘
        ((act (timePower F n)) ∘ (post hf.continuous ∘ partialRamp))) := by
    funext q
    change _ = primitive (act (timePower F n) (post hf.continuous (partialRamp q))) 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    let t : I := ⟨r,hr⟩
    change r^n • f q.1 (r • q.2) = ((clamp r:ℝ)^n) •
      Function.uncurry f (partialRamp q (clamp r))
    rw [partialRamp_apply,show clamp r = t from Set.projIcc_of_mem _ hr]
    rfl
  rw [he]
  exact hh

theorem primitive_smooth (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun q : E × E => radialPrimitive (f q.1) q.2) :=
  (weighted (f := fun p => moment 0 (fderiv ℝ (f p)))
    (weighted (f := fun p => fderiv ℝ (f p)) (vertical hf) 0) 0).clm_apply contDiff_snd
end Family
end
end PolarHeat.Geometry
