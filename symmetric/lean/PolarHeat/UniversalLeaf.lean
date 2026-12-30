/-
Data of a single factor on the universal cover. The flat and curved alternatives are explicit.
-/
import PolarHeat.CenterCharacterization
import PolarHeat.FlatCentralAction
import PolarHeat.FlatMetricCover
import PolarHeat.IntrinsicIrreducible

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

/-- Coordinates of a simply connected lifted factor over its compact leaf. -/
structure UniversalLeaf (X : Type) [MetricSpace X] (Q : ι → Factor V) (a : V → X) where
  N : Type
  metric : MetricSpace N
  axis : V → N
  p : N → X
  cover : letI := metric
          Covering p
  projects : ∀ x, p (axis x) = a x
  simple : letI := metric
           SimplyConnectedSpace N
  shape : letI := metric
          (IsEmpty ι ∧ Isometry axis ∧ Function.Surjective axis) ∨
            (RootConnected Q ∧ CompactSpace N ∧ Irreducible N ∧
              Marked N Q (corootSpan Q) axis ∧ Isometry p)
  symmetry : letI := metric
             N → N ≃ᵢ N
  mirrors : letI := metric
            PointReflections symmetry
  action : letI := metric
           CentralAction Q (corootSpan Q) axis symmetry
end
end PolarHeat.Riemann
