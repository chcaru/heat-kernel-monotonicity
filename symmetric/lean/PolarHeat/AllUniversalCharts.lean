/-
Transport the coroot presentation to any symmetric universal Riemannian cover.
-/
import PolarHeat.UniversalCoroot
import PolarHeat.UniversalIsometry
import PolarHeat.GlobalForms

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

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (u : Riemann.Symmetric T Y)
include q s u

theorem Restricted.universal_chart (hc : curved Q = ⊤)
    [SimplyConnectedSpace Y] {p : Y → X} (c : LocalCover p) :
    Nonempty (Restricted T Y Q (corootSpan Q)) := by
  obtain ⟨Z,_,_,_,r,sz,k,sc,⟨b⟩⟩ := q.universal s hc
  haveI := sz.compact
  haveI := sz.distance
  haveI := u.compact
  haveI := u.distance
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace T Y
  haveI : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace E Z
  obtain ⟨f⟩ := k.metric.unique c (segments E) (segments T)
  have h : LocalCover (⇑f) := by
    refine ⟨f.surjective,isLocalHomeomorph_iff_isCoveringMap.mp f.toHomeomorph.isLocalHomeomorph,?_⟩
    exact fun _ => ⟨1,one_pos,fun _ _ _ _ => f.dist_eq _ _⟩
  obtain ⟨R⟩ := sz.reflections
  obtain ⟨d⟩ := b.central_action sz R
  obtain ⟨D,hD,_⟩ := b.classify_cover sz R d u h
  obtain ⟨t,-⟩ := hD.flat
  rw [← (t.simply_iff u).mp inferInstance]
  exact ⟨t⟩

end
end PolarHeat.Riemann
