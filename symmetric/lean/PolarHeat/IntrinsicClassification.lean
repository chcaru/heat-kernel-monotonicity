/-
Close the intrinsic classification, including the fixed rise on excluded irreducibles.
-/
import PolarHeat.ManifoldCartanEntry
import PolarHeat.ManifoldReduction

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

open Deck

theorem cartan_problem : CartanProblem := by
  intro Y _ W _ _ _ J _ P L r hc
  exact r.entry hc

/-- Theorems 1.1, 1.2 and 12.1 on the intrinsic Riemannian domain. -/
theorem manifold_classification :
    GlobalClaim E X ∧ IrreducibleClaim E X ∧ FiniteClaim E X :=
  cartan_problem.claims

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

theorem Symmetric.classification : Equivalent K (Listed X) :=
  s.equivalent_of_blocks k cartan_problem.blocks

theorem Symmetric.excluded (i : Irreducible X) (n : ¬Listed X) :
    {t | Good K t}.Finite ∧ FixedRise K := by
  obtain ⟨W,_,_,_,J,_,P,L,⟨p⟩,⟨c⟩⟩ := (cartan_problem.irreducible s i).1
  apply p.exclusion s k c
  intro h
  exact n ((List.TFAE.out (s.classification k) 1 2).mp
    ((List.TFAE.out (p.cartan s k c).1 2 1).mp h))
end
end PolarHeat.Riemann
