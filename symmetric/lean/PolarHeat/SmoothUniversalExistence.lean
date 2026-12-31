/-
Existence of a simply connected smooth Riemannian covering with a global tensor decomposition.
-/
import PolarHeat.SmoothUniversalProduct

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

open Deck

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric
open CompactModel

variable (s : Symmetric E X)
include s

theorem Symmetric.smooth_universal :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : SimplyConnectedSpace Y)
      (_ : ChartedSpace E Y) (_ : IsManifold 𝓘(ℝ,E) ∞ Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
      (_ : IsRiemannianManifold 𝓘(ℝ,E) Y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
      (p : Y → X), SmoothCover E p ∧ PolarHeat.Joined Y ∧ DeRham.Product E Y := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  obtain ⟨W,a,b,d,J,f,P,L,m,_,c,j,k,_⟩ := s.universal_at s.connected.toNonempty.some
  obtain ⟨v,n,h,g,t,r⟩ := c.smooth_model E k
  exact ⟨m.Space,inferInstance,j,v,n,h,t,g,m.map,r,k,s.de_rham c⟩

end
end PolarHeat.Riemann
