/-
Compact symmetric manifolds, their intrinsic distance, covering spaces and geodesics.
-/
import PolarHeat.IntrinsicVolume
import PolarHeat.LocalProjection
import Mathlib.Topology.Covering.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The distance is the infimum of lengths of continuously differentiable paths.
The tensor, its smoothness and smooth point symmetries are explicit. -/
structure Symmetric (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] : Prop where
  compact : CompactSpace X
  connected : ConnectedSpace X
  manifold : IsManifold 𝓘(ℝ, E) ∞ X
  tensor : letI := manifold
           IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)
  continuous : letI := manifold
               IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)
  distance : IsRiemannianManifold 𝓘(ℝ, E) X
  symmetries : GloballySymmetric E X

omit [FiniteDimensional ℝ E] in
lemma Symmetric.intrinsic (h : Symmetric E X) (x y : X) :
    edist x y = riemannianEDist 𝓘(ℝ, E) x y := by
  haveI := h.distance
  exact IsRiemannianManifold.out x y

/-- A metric direct product with two nontrivial factors. -/
def Splits (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (A B : Type) (_ : MetricSpace A) (_ : MetricSpace B) (_ : Nontrivial A)
    (_ : Nontrivial B) (e : Y ≃ A × B), ∀ a b : Y,
    dist a b ^ 2 = dist (e a).1 (e b).1 ^ 2 + dist (e a).2 (e b).2 ^ 2

/-- A Riemannian covering in metric terms. -/
def LocalCover {Y : Type} [MetricSpace Y] (p : Y → X) : Prop :=
  Function.Surjective p ∧ IsCoveringMap p ∧
  ∀ y, ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.ball y r, ∀ b ∈ Metric.ball y r,
    dist (p a) (p b) = dist a b

/-- Irreducibility and compact type refer to the universal Riemannian
cover. Require the global distance upstairs to be intrinsic as well as
locally correct. This excludes the point, circle and nontrivial products. -/
def Irreducible (X : Type) [MetricSpace X] : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : SimplyConnectedSpace Y)
    (_ : Nontrivial Y) (p : Y → X), LocalCover p ∧ PolarHeat.Joined Y ∧ ¬ Splits Y

/-- An affinely parametrized geodesic on the real line, with the indicated speed. -/
def Geodesic (u : ℝ) (γ : ℝ → X) : Prop :=
  ∀ t : ℝ, ∃ r > (0:ℝ), ∀ s ∈ Metric.ball t r, ∀ w ∈ Metric.ball t r,
    dist (γ s) (γ w) = |s-w| * u

end
end PolarHeat.Riemann
