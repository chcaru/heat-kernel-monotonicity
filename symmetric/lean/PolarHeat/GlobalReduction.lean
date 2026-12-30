/-
Reduce Theorems 1.1 and 12.1 to compact irreducibility and Cartan coordinates for connected root blocks.
-/
import PolarHeat.SectorsListed
import PolarHeat.PaperClaims

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

theorem Symmetric.necessary_of_blocks (a : BlockGeometry) (hi : InfinitelyOften K) :
    Listed X := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨A⟩ := s.reflections
  let x := Classical.arbitrary X
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := A.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  have d := (A.restricted h x hf).sectors s k hi
  exact (A.orbit h x).sectors_listed hf d (A.central h x hf) a (s.canonical k) hi

theorem Symmetric.equivalent_of_blocks (a : BlockGeometry) : Equivalent K (Listed X) := by
  have m : Classification K (Listed X) := by
    refine ⟨fun h => (s.sufficient k h).1,fun hn => ?_⟩
    rw [← Set.not_infinite]
    exact fun hi => hn (s.necessary_of_blocks k a (infinitely_iff.mpr hi))
  exact equivalent_of_tfae m.equivalent

omit s k [MeasurableSpace X] [BorelSpace X] in
theorem global_of_blocks (a : BlockGeometry) : GlobalClaim E X := by
  intro h
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨h.kernel.1, fun _ _ m => h.equivalent_of_blocks m a⟩

end
end PolarHeat.Riemann
