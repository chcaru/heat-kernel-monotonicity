/-
Build the restricted data on each diagonal quotient from its distance formula.
-/
import PolarHeat.RoundPeriods
import PolarHeat.RoundRays
import PolarHeat.RoundDifferential
import PolarHeat.ManifoldList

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

open RoundRoot
attribute [local instance] JacobiFrame.normed JacobiFrame.inner

def restricted (u : UnitVec F) (a : Pair E) (hd : 2 ≤ finrank ℝ F) :
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    Restricted (Two F) X (roots u r ρ) (RoundRoot.periods u r ρ) := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  exact {
    simple := simple u h.pos h.right hd
    nonzero := nonzero u h.pos h.right
    J := jacobi u r ρ
    expo := p ∘ s.great r ρ a
    smooth := s.great_smooth h a
    initial := s.initial h a
    rays := s.rays h a
    periods := s.period_iff h u a
    jacobi := s.jacobi_formula h u a }
end Frames
end
end PolarHeat.Round
