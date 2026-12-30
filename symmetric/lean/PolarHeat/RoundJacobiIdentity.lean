/-
Identify the intrinsic exponential derivative with the two-root Jacobi form at all parameters.
-/
import PolarHeat.RoundJacobiFormula
import PolarHeat.RoundDifferential

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Projection r p)

variable [Nonempty (UnitVec F)]

open RoundRoot
attribute [local instance] JacobiFrame.normed JacobiFrame.inner

theorem jacobi_formula (u : UnitVec F) (a : Pair E) (z : Two ℝ) (w : Two F) :
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    ‖mfderiv 𝓘(ℝ,Two F) 𝓘(ℝ,Two F) (p ∘ s.great r a) ((jacobi u r).axis z) w‖^2 =
      (jacobi u r).form z w := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  change ‖mfderiv 𝓘(ℝ,Two F) 𝓘(ℝ,Two F) (p ∘ s.great r a) (RoundRoot.plane u z) w‖^2 = _
  rw [s.differential h,RoundRoot.model u w h.pos]
  change s.distortion r a.1 (z.fst • u.val) w.fst + s.distortion r a.2 (z.snd • u.val) w.snd = _
  rw [distortion,distortion,smul_smul,smul_smul,s.jacobi_length,s.jacobi_length]
end Frames
end
end PolarHeat.Round
