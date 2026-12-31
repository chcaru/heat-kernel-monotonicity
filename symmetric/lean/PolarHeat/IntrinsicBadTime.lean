/-
Time-by-time failure in the intrinsic formulation, also valid without symmetry.
-/
import PolarHeat.MetricFromTensor
import PolarHeat.BadSnapshot

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [FiniteDimensional ℝ E]

open Levi Affine

theorem bad_time (o : X) :
    letI := intrinsic E X
    letI := borel X
    ∀ {C : Connection E X} {μ : Measure X} {u : ℝ → X → ℝ},
    PointHeat C μ o u → ∀ {t : ℝ}, 0 < t →
    (¬ Affine.Good E o u t ↔
      ∃ γ : ℝ → X, γ 0 = o ∧ Affine.Minimizing E γ ∧ γ 1 ≠ o ∧
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
          ∀ v ∈ Set.Ioo a b, ∃ d, 0 < d ∧ HasDerivAt (u t ∘ γ) d v) := by
  letI := intrinsic E X
  letI := agrees (E:=E) (X:=X)
  letI := borel X
  intro C μ u h t ht
  exact Affine.bad ht ((h.twice _ ht).of_le (by decide))

end TensorIsometry
end
end PolarHeat.Riemann
