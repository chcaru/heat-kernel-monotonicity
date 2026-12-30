/-
The interior expansion needed by the cancellation calculation, for the intrinsic heat kernel.
-/
import PolarHeat.RestrictedInterior
import PolarHeat.StarFlow
import PolarHeat.DirectCriterion
import PolarHeat.IntrinsicSheets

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

theorem Restricted.star_flow (hq : Λ = corootSpan Q) :
    StarFlow Q (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) := by
  subst Λ
  haveI := s.compact
  obtain ⟨g,hp,hc,hg,_,hu⟩ := q.presentation s
  have he : (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) = onFlat g.T K := by
    funext t z
    rw [onFlat,hp,hc]
    rfl
  have hi := q.star s k rfl
  rw [he] at hi ⊢
  haveI := k.volume.1
  obtain ⟨p⟩ := (hu k).spectral
  refine ⟨hg.central,g.weyl,fun i => ⟨_,(q.J.rank i).symm⟩,(hu k).polar,
    PDE.joint (p.spectrum g.D),hi,?_⟩
  intro ε hε
  filter_upwards [(s.gaussian k).2 ε hε] with t ht a ha
  rw [← (g.M.cell g.T.mem).mp ha]
  exact ht _ _

theorem Restricted.interior_correction (hq : Λ = corootSpan Q) :
    ClassicalType.InteriorCorrection Q (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) :=
  (q.star_flow s k hq).interior_correction
end
end PolarHeat.Riemann
