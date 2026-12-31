/-
The smooth factors on the universal model. Only the distinguished Euclidean coordinate may be trivial.
-/
import PolarHeat.JoinedSmoothCover
import PolarHeat.IntrinsicUniversal
import PolarHeat.EuclideanDeRham
import PolarHeat.SmoothIrreducibleCriterion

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

namespace CompactModel
variable (m : CompactModel X Q Λ)

theorem piece_metric (i : Index Q Λ) :
    let Y := (m.leaf i).N
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (_ : ChartedSpace F Y) (_ : IsManifold 𝓘(ℝ,F) ∞ Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y))
      (_ : IsRiemannianManifold 𝓘(ℝ,F) Y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)),
      (i = flatIndex Q Λ → DeRham.Euclidean F Y) ∧
      (i ≠ flatIndex Q Λ → Nontrivial Y ∧ Symmetric F Y ∧ ¬ ProductMetric.SmoothSplit F Y) := by
  let u := m.leaf i
  haveI := u.simple
  by_cases h : i = flatIndex Q Λ
  · obtain ⟨B,a,b,c,j,g,s,_⟩ := m.factors.space i
    letI := s.manifold
    letI := s.tensor
    letI := s.distance
    obtain ⟨f,n,l,r,d,_⟩ := u.cover.localCover.smooth_model B u.cover.upstairs
    refine ⟨B,a,b,c,f,n,l,d,r,fun _ => ?_,fun he => (he h).elim⟩
    have he : Isometry u.axis ∧ Function.Surjective u.axis := by
      unfold u
      rw [h]
      exact m.euclidean
    exact DeRham.euclidean he.1 he.2
  obtain ⟨hr,_,_,_,⟨B,a,b,c,j,g,s,q,_⟩,_⟩ := m.curved_leaf h
  exact ⟨B,a,b,c,j,s.manifold,g,s.distance,s.tensor,fun he => (h he).elim,
    fun _ => ⟨q.nontrivial_of_root s hr.some,s,mt (ProductMetric.split_iff s).mpr (q.nonsplit s hr)⟩⟩

end CompactModel

end
end PolarHeat.Riemann
