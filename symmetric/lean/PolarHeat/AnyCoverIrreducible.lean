/-
The compact-type irreducibility test can be performed on any prescribed smooth universal cover.
-/
import PolarHeat.SymmetryOfCompactCover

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

variable {Y : Type} [MetricSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

variable [SimplyConnectedSpace Y] {p : Y → X} (h : RiemannianCover E F p)
include h

theorem Symmetric.irreducible_cover :
    CoverCriterion.CompactIrreducible E X ↔
      CompactSpace Y ∧ Nontrivial Y ∧ ¬ ProductMetric.SmoothSplit F Y := by
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  have c := h.localCover
  constructor
  · rintro ⟨Z,d,g,j,t,a,n,u,v,b,q,ho,hq,i,ns⟩
    have z := CoverCriterion.symmetric s i hq ho
    letI : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace E Z
    let y := Classical.arbitrary Y
    obtain ⟨x,hx⟩ := ho (p y)
    obtain ⟨e,-,-⟩ := c.smooth_at F (CoverCriterion.covering i hq ho).metric (segments E) y x hx
    letI := e.symm.toHomeomorph.compactSpace
    refine ⟨inferInstance,e.toEquiv.nontrivial,fun he => ns ?_⟩
    apply (ProductMetric.split_iff z).mp
    obtain ⟨A,B,m,l,nt,nu,f,r⟩ := (ProductMetric.split_iff (s.compact_universal h)).mpr he
    refine ⟨A,B,m,l,nt,nu,e.symm.toEquiv.trans f,fun a b => ?_⟩
    have hab := r (e.symm a) (e.symm b)
    rw [e.symm.dist_eq] at hab
    exact hab
  rintro ⟨g,t,ns⟩
  exact (CoverCriterion.irreducible s).mp
    ⟨Y,inferInstance,g,inferInstance,t,p,c,(s.all_universal h).1,
      mt (ProductMetric.split_iff (s.compact_universal h)).mp ns⟩

end
end PolarHeat.Riemann
