/-
Every smooth simply connected Riemannian covering is joined and has a de Rham decomposition. No assumption on lengths, diameter or compactness upstairs is needed.
-/
import PolarHeat.SmoothUniversalExistence
import PolarHeat.RiemannianProjection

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

theorem Symmetric.all_universal [SimplyConnectedSpace Y] {p : Y → X}
    (h : RiemannianCover E F p) : PolarHeat.Joined Y ∧ DeRham.Product F Y := by
  letI := s.distance
  have c := h.localCover
  refine ⟨?_,s.de_rham c⟩
  intro x y
  obtain ⟨W,a,b,d,J,f,P,L,m,e,_⟩ := s.universal_model (F:=F) c x
  obtain ⟨γ,hg,hx,hy⟩ := m.covering.upstairs (e x) (e y)
  exact ⟨e.symm ∘ γ,by simpa only [Segment,Function.comp_apply,e.symm.dist_eq] using hg,
    by simp [hx],by simp [hy]⟩

end
end PolarHeat.Riemann
