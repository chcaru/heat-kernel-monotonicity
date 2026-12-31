/-
Theorem 1.2 directly from Levi-Civita curvature, with existence on every flat through every pole, and a fixed geodesic at each excluded space.
-/
import PolarHeat.ThroughTangent
import PolarHeat.CurvatureEntry
import PolarHeat.LeastLengthTable

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open Real PDE Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι]

variable (s : Symmetric E X) {L : Submodule ℤ V} {Q : ι → Factor V}

include s
open ProductMetric

theorem Symmetric.curvature_order (i : CoverCriterion.CompactIrreducible E X) (o : X) :
    (∀ (x : X) (z : TangentSpace 𝓘(ℝ,E) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), z ∈ F ∧ FlatAxes E x F.subtypeₗᵢ) ∧
    (∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Factor V) (L : Submodule ℤ V),
        CurvatureData E x A Q L ∧ Nonempty (Cartan Q)) ∧
    ForSource E o (fun u =>
      ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
        {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V},
        CurvatureData E x A Q L → Nonempty (Cartan Q) ∧
          ∀ c : Cartan Q, Affine.Classification E o u (c.Listed L) ∧
            (¬c.Listed L → Affine.Fixed E o u)) := by
  obtain ⟨b,p⟩ := (Affine.table_order s i o).2
  refine ⟨s.through_axes,?_,b,?_⟩
  · intro x V _ _ A ha
    obtain ⟨ι,f,Q,L,q⟩ := s.on_axes ha
    exact ⟨ι,f,Q,L,q,s.entry_on_axes i q⟩
  intro μ u v k x V _ _ A ι _ Q L q
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  obtain ⟨a⟩ := s.curvature_iff.mpr ⟨x,A,q⟩
  exact ⟨s.entry_on_axes i q,p μ u v k a⟩

end
end PolarHeat.Riemann
