/-
Theorem 1.3 with smooth geodesics of least length, for any Riemannian realization of a lattice quotient.
-/
import PolarHeat.LeastLengthAlternative
import PolarHeat.SingleSourceFlat

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

open IntervalChart
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open FlatBlocks IsolatedSymmetry

theorem torus_order {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) (o : X) :
    ForSource E o (fun u => Classification E o u (StandardSum L) ∧
      (¬StandardSum L → Fixed E o u)) := by
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨a,b,f⟩ := (torus_all L).1
  have s := realization (E:=E) e f
  obtain ⟨d,h⟩ := source_torus (E:=E) e o
  exact ⟨d,fun μ u v k => ⟨(Affine.classification s).mpr (h μ u v k).1,
    fun n => (fixed s).mpr ((h μ u v k).2 n)⟩⟩

end Affine

end
end PolarHeat.Riemann
