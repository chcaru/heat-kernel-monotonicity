/-
Metric and smooth definitions agree for all flat immersions and all maximal images.
-/
import PolarHeat.IsometricFlatImmersion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable (s : Symmetric E X)
include s

variable (E) in
def ImmersedFlat (S : Set X) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
    (_ : FiniteDimensional ℝ W) (f : W → X), FlatImmersion E f ∧ range f = S

theorem Symmetric.immersion : FlatMap f ↔ FlatImmersion E f := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  rw [immersion_iff,← s.flat_iff]
  exact ⟨fun h => ⟨s.flat_smooth h,h⟩,And.right⟩

theorem Symmetric.immersed : FlatImage S ↔ ImmersedFlat E S := by
  unfold FlatImage ImmersedFlat
  simp_rw [s.immersion]

theorem Symmetric.max_immersed : MaximalFlat S ↔
    ImmersedFlat E S ∧ ∀ U, ImmersedFlat E U → S ⊆ U → U ⊆ S := by
  unfold MaximalFlat
  simp_rw [s.immersed]

end
end PolarHeat.Riemann
