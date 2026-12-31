/-
The classification with smooth Riemannian products of the listed factors and the one-pole statements.
-/
import PolarHeat.SmoothProductList
import PolarHeat.PoleFailures

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem classification (s : Symmetric E X) :
    ForHeat E X (fun K => Equivalent K (SmoothListed E X) ∧
      (¬SmoothListed E X → {t | Good K t}.Finite) ∧
      ∀ o : X, PoleClaim K o (SmoothListed E X) ∧
        (Irreducible X → ¬SmoothListed E X → LateRiseAt K o)) := by
  rw [← propext (list s)]
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨h,g⟩ := manifold_classification.1 s
  exact ⟨h,fun μ K k => ⟨g μ K k,(g μ K k).finite,fun o =>
    ⟨s.global_at k o,fun i n => (s.irreducible_at k o i n).2⟩⟩⟩

end ProductMetric

end
end PolarHeat.Riemann
