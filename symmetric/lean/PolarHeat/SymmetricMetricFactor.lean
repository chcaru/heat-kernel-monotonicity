/-
A metric direct factor of a compact symmetric manifold admits a smooth symmetric realization.
-/
import PolarHeat.SmoothRectangleFactor
import PolarHeat.TensorClassification

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def Model (A : Type) [MetricSpace A] : Prop :=
  ∃ (Z : Type) (_ : MetricSpace Z) (F : Type) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (_ : ChartedSpace F Z) (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,F) z))
    (_ : A ≃ᵢ Z), Symmetric F Z

theorem factor (s : Symmetric E X) {A B : Type} [MetricSpace A] [MetricSpace B]
    (p : Rectangle X A B) : Model A := by
  letI := s.compact
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  let x : X := s.connected.toNonempty.some
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := (inferInstance : FiniteDimensional ℝ E)
  let q := R.orbit h x
  obtain ⟨d⟩ := q.normal
  let l := p.leaf d R.metric
  obtain ⟨e⟩ := p.leaf_iso d R.metric
  letI := l.atlas
  letI := l.manifold
  letI := l.speeds.tensor
  exact ⟨q.piece (p.directions d),inferInstance,p.directions d,inferInstance,inferInstance,
    inferInstance,_,_,e,l.realized⟩

end ProductMetric

end
end PolarHeat.Riemann
