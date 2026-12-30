/-
Irreducibility of compact type is equivalent to the intrinsic restricted roots being nonempty, spanning and connected.
-/
import PolarHeat.CoverConnected
import PolarHeat.ConnectedIrreducible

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

include q s in
theorem Restricted.irreducible_iff : Irreducible X ↔ RootConnected Q := by
  refine ⟨?_,q.irreducible s⟩
  rintro ⟨Y,_,_,_,_,p,c,hy,hn⟩
  exact q.cover_connected s c hy hn

theorem Realizes.irreducible_iff (r : Realizes X Q Λ) : Irreducible X ↔ RootConnected Q := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  exact p.irreducible_iff h

end
end PolarHeat.Riemann
