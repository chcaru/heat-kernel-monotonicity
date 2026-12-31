/-
A transversal of the periods by coroots parametrizes the entire fiber over the origin on any universal cover.
-/
import PolarHeat.AllUniversalCharts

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

omit [FiniteDimensional ℝ V] in
include q s in
theorem Restricted.sheets {τ : Type} [Finite τ] {w : τ → V}
    (tr : Transversal Λ (corootSpan Q) w) [SimplyConnectedSpace Y]
    {p : Y → X} (c : LocalCover p) :
    Nonempty (τ ≃ {y // p y = q.expo 0}) := by
  obtain ⟨Z,_,_,_,r,sz,k,R,⟨d⟩⟩ := q.period_cover s le_rfl tr
  obtain ⟨b,-⟩ := q.lift_presentation k d
  haveI := b.simply_connected sz le_rfl
  letI := Pullback.charts E c.2.1.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  haveI : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace E Z
  obtain ⟨f,hf⟩ := k.metric.homeo c
  have he (x : V) : p (f (d.axis x)) = q.expo (q.J.axis x) :=
    (congrFun hf _).trans (d.projects _)
  let g : τ → {y // p y = q.expo 0} := fun i =>
    ⟨f (d.axis (w i)),(he _).trans ((q.periods _).mpr (tr.periods i))⟩
  refine ⟨Equiv.ofBijective g ⟨fun i j e => tr.unique i j ((d.same _ _).mp
    (f.injective (congrArg Subtype.val e))),?_⟩⟩
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := f.surjective y
  have hz : r z = (q.expo ∘ q.J.axis) 0 := by
    rw [← congrFun hf z,Function.comp_apply,hy,Function.comp_apply,map_zero]
  obtain ⟨v,rfl⟩ := d.through z hz
  obtain ⟨i,hi⟩ := tr.complete v ((q.periods _).mp ((he _).symm.trans hy))
  exact ⟨i,Subtype.ext (congrArg f ((d.same _ _).mpr hi).symm)⟩

end
end PolarHeat.Riemann
