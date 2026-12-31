/-
All unweighted rows at any two poles agree on the answer. This also removes the choice of Cartan coordinates.
-/
import PolarHeat.UnweightedOrder
import PolarHeat.CurvatureProductList

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (s : Symmetric E X) {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x}
    (q : CurvatureData E x A Q Λ)

attribute [local instance] tangentFinite

open Deck

open ProductMetric

include s in
theorem Symmetric.row_iff (i : CoverCriterion.CompactIrreducible E X)
    (h : FlatAxes E x A) (hl : ∀ v, v ∈ Λ ↔ Endpoint E x (A v) x)
    (k : Dynkin.Shape (restrictedRoots E x A)) :
    k.Listed Λ (Nat.card (FundamentalGroup X x)) ↔ CurvatureTable E X := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_injective A.toLinearMap A.injective
  constructor
  · intro hk
    obtain ⟨ι,_,P,L,g⟩ := s.on_axes h
    have he : L = Λ := Submodule.ext fun v => (g.periods v).trans (hl v).symm
    subst L
    obtain ⟨c,hc⟩ := s.shape_read g i k
    exact ⟨V,inferInstance,inferInstance,inferInstance,ι,inferInstance,P,Λ,x,A,c,g,hc.mpr hk⟩
  rintro ⟨W,_,_,_,κ,_,P,L,y,B,c,g,hc⟩
  letI : MeasurableSpace X := borel X
  obtain ⟨⟨μ,u,v,b⟩,r⟩ := s.shape_order i x
  have hr := (r μ u v b x A h Λ hl k).1.1
  have ht := (((s.curvature_order i x).2.2.2 μ u v b y B g).2 c).1.1
  exact (List.TFAE.out hr 0 2).mp ((List.TFAE.out ht 2 0).mp hc)

end
end PolarHeat.Riemann
