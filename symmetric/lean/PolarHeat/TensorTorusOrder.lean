/-
Theorem 1.3 for each quotient, including existence of its smooth tensor, exact quotient distance and classification from one unit mass at every pole.
-/
import PolarHeat.MetricFromTensor
import PolarHeat.LeastLengthTorus

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open FlatBlocks

theorem lattice_order (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (_ : ChartedSpace E (Flat L)) (_ : IsManifold 𝓘(ℝ,E) ∞ (Flat L))
      (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x)),
      IsRiemannianManifold 𝓘(ℝ,E) (Flat L) ∧ Symmetries E (Flat L) ∧
        ∀ o : Flat L, ForSource E o (fun u => Affine.Classification E o u (StandardSum L) ∧
          (¬StandardSum L → Affine.Fixed E o u)) := by
  obtain ⟨a,b,s⟩ := (torus_all L).1
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  letI := s.connected
  exact ⟨a,s.manifold,b,s.tensor,s.distance,iff_symmetric.mpr s,
    Affine.torus_order (IsometryEquiv.refl _)⟩

end TensorIsometry

end
end PolarHeat.Riemann
