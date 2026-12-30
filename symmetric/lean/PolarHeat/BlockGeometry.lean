/-
Isolate the remaining geometric assertions on connected restricted root systems.
-/
import PolarHeat.AllowedFactor
import PolarHeat.ConnectedBlock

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

/-- The geometric problem left by the separation argument. -/
def BlockGeometry : Prop :=
  ∀ {Y : Type} [MetricSpace Y] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {J : Type} [Fintype J] {P : J → Factor W} {L : Submodule ℤ W},
    Realizes Y P L → RootConnected P → Irreducible Y ∧ Nonempty (Cartan P)

theorem Realizes.connected (a : BlockGeometry) {S : Submodule ℝ V} (hc : CentralForm Q Λ)
    {i : ι} (he : S = block Q i) (r : Realizes X (rootsIn Q S) (periodsIn Λ S)) :
    Dichotomy X (Allowed X) := by
  subst S
  obtain ⟨hi,⟨c⟩⟩ := a r (connected_block hc.nonzero i)
  exact r.allowed hi c

end
end PolarHeat.Riemann
