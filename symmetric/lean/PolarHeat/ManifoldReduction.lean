/-
The remaining intrinsic targets follow from existence of the Cartan coordinates.
-/
import PolarHeat.IntrinsicIrreducible
import PolarHeat.GlobalReduction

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

/-- Existence of an explicit Cartan coordinate family for every realized
nonempty spanning connected restricted root system. -/
def CartanProblem : Prop :=
  ∀ {Y : Type} [MetricSpace Y] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {J : Type} [Fintype J] {P : J → Factor W} {L : Submodule ℤ W},
    Realizes Y P L → RootConnected P → Nonempty (Cartan P)

theorem CartanProblem.blocks (h : CartanProblem) : BlockGeometry := by
  intro Y _ W _ _ _ J _ P L r hc
  exact ⟨r.irreducible hc,h r hc⟩

theorem CartanProblem.irreducible (h : CartanProblem) : IrreducibleClaim E X := by
  intro s i
  haveI := s.connected
  obtain ⟨W,_,_,_,J,_,P,L,q,_⟩ := s.factors_at (Classical.arbitrary X)
  have r : Realizes X P L := ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,s,⟨q⟩⟩
  refine ⟨⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,P,L,⟨q⟩,
    h r ((r.irreducible_iff).mp i)⟩,?_⟩
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  refine ⟨s.kernel.1,?_⟩
  intro μ K k U _ _ _ I _ A D p c
  exact p.cartan s k c

theorem CartanProblem.claims (h : CartanProblem) :
    GlobalClaim E X ∧ IrreducibleClaim E X ∧ FiniteClaim E X :=
  ⟨global_of_blocks h.blocks,h.irreducible,(global_of_blocks h.blocks).finite⟩

end
end PolarHeat.Riemann
