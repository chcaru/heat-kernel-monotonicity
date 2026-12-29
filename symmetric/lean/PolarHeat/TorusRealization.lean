/-
Every full Euclidean lattice gives a compact connected globally symmetric Riemannian manifold.
-/
import PolarHeat.TorusSymmetry
import PolarHeat.TorusDistance
import PolarHeat.FlatIntrinsic
import PolarHeat.SymmetricManifold

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

variable [FiniteDimensional ℝ E] [IsZLattice ℝ L]

theorem symmetric (h : Atlas L) :
    letI := h.tensor
    Symmetric E (Flat L) := by
  letI := h.tensor
  exact {
    compact := FlatLaw.compact L
    connected := (show Function.Surjective (proj L) from QuotientAddGroup.mk_surjective).connectedSpace
      (projection L).continuous
    manifold := ‹IsManifold 𝓘(ℝ,E) ∞ (Flat L)›
    tensor := h.smooth_tensor
    continuous := h.continuous_tensor
    distance := h.distance
    symmetries := h.symmetries }

end Atlas

/-- Existence part of the geometric realization in Theorem 1.3. -/
theorem realization [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ (_ : ChartedSpace E (Flat L))
      (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ, E) x)),
      Symmetric E (Flat L) := by
  obtain ⟨c,h⟩ := atlas_exists L
  letI := h.smooth
  exact ⟨c,h.tensor,h.symmetric⟩

end
end PolarHeat.Riemann.Torus
