/-
Every curvature presentation on an irreducible compact symmetric space has a Cartan entry.
-/
import PolarHeat.CurvatureCriterion
import PolarHeat.ManifoldCartanEntry
import PolarHeat.IntrinsicIrreducible
import PolarHeat.SmoothIrreducibleCriterion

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

theorem Symmetric.entry_on_axes (i : CoverCriterion.CompactIrreducible E X)
    {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x} (q : CurvatureData E x A Q L) :
    Nonempty (Cartan Q) := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  have h := s.curvature_iff.mpr ⟨x,A,q⟩
  have r : Realizes X Q L := ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,h⟩
  exact r.entry (r.irreducible_iff.mp ((CoverCriterion.irreducible s).mpr i))

end
end PolarHeat.Riemann
