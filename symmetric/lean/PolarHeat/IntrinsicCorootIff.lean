/-
Recover the coroot lattice from simple connectivity, also for reducible spaces.
-/
import PolarHeat.UniversalCoroot
import PolarHeat.UniversalSource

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

variable {D : Submodule ℤ V}

open Deck
include s q

theorem Restricted.simply_iff : SimplyConnectedSpace X ↔ Λ = corootSpan Q := by
  refine ⟨fun h => ?_,fun hp => q.simply_connected s hp.le⟩
  haveI := s.compact
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  have hx : CompactSource X := ⟨X,inferInstance,inferInstance,inferInstance,
    inferInstance,id,continuous_id,(Homeomorph.refl X).isOpenMap⟩
  have ca : LocalCover (id : X → X) :=
    ⟨Function.surjective_id,isLocalHomeomorph_iff_isCoveringMap.mp
      (Homeomorph.refl X).isLocalHomeomorph,fun _ => ⟨1,one_pos,fun _ _ _ _ => rfl⟩⟩
  obtain ⟨g,-,-,a,-⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,w,tr⟩ := coroot_transversal a.central (q.full_of_source s hx)
  obtain ⟨Y,_,_,_,p,sy,c,_,⟨d⟩⟩ := q.period_cover s le_rfl tr
  obtain ⟨r,_⟩ := q.lift_presentation c d
  haveI := r.simply_connected sy le_rfl
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  obtain ⟨f,hf⟩ := c.metric.homeo ca
  have hi : Function.Injective p := hf ▸ f.injective
  refine le_antisymm (fun v hv => ?_) a.central.lower
  have he : d.axis v = d.axis 0 := hi (by
    rw [d.projects,d.projects,Function.comp_apply,Function.comp_apply,map_zero]
    exact (q.periods v).mpr hv)
  simpa only [sub_zero] using (d.same v 0).mp he

end
end PolarHeat.Riemann
