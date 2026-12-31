/-
Quantify over solutions based at just one prescribed point. Both formulations include existence.
-/
import PolarHeat.ExtendDelta
import PolarHeat.PaperClaims

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def ForSource (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (o : X) (P : (ℝ → X → ℝ) → Prop) : Prop :=
  letI : MeasurableSpace X := borel X
  (∃ (μ : Measure X) (u : ℝ → X → ℝ), ProbabilityVolume E μ ∧ DeltaSolution E μ o u) ∧
    ∀ (μ : Measure X) (u : ℝ → X → ℝ), ProbabilityVolume E μ → DeltaSolution E μ o u → P u

theorem Symmetric.single (h : Symmetric E X) (o : X) (P : (ℝ → X → ℝ) → Prop) :
    ForSource E o P ↔ ForHeat E X (fun K => P (fun t => K t o)) := by
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI := h.compact
  letI := h.manifold
  letI := h.distance
  letI := h.tensor
  constructor
  · rintro ⟨⟨μ,u,v,d⟩,f⟩
    obtain ⟨K,k,_⟩ := d.extend h v
    exact ⟨⟨μ,K,k⟩,fun ν L l => f ν _ l.volume (l.delta.2 o)⟩
  rintro ⟨⟨μ,K,k⟩,f⟩
  refine ⟨⟨μ,_,k.volume,k.delta.2 o⟩,?_⟩
  intro ν u v d
  obtain ⟨L,l,rfl⟩ := d.extend h v
  exact f ν L l

end
end PolarHeat.Riemann
