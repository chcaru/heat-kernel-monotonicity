/-
The quotient embedding pulls the metric tensor back to the Euclidean one.
-/
import PolarHeat.FlatDescentSmooth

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

variable {L : Submodule ℤ V} [DiscreteTopology L] [ChartedSpace V (Flat L)]
    [IsManifold 𝓘(ℝ,V) ∞ (Flat L)] {g : Flat L → X}

namespace Torus.Atlas

omit [FiniteDimensional ℝ E] in
theorem descend_tensor (h : Atlas L) (hs : FlatImmersion E (g ∘ proj L)) :
    letI := h.tensor
    ∀ x, ∀ v w : TangentSpace 𝓘(ℝ,V) x,
      ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) g x v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) g x w⟫ = ⟪v,w⟫ := by
  letI := h.tensor
  intro x
  obtain ⟨a,rfl⟩ := (show Function.Surjective (proj L) from QuotientAddGroup.mk_surjective) x
  intro v w
  have ht := hs.2.1 a (v : V) (w : V)
  have hc := h.descend hs.1
  rw [mfderiv_comp a ((hc _).mdifferentiableAt (by simp))
    ((h.proj_smooth a).mdifferentiableAt (by simp)),h.proj_deriv] at ht
  exact ht

end Torus.Atlas

end
end PolarHeat.Riemann
