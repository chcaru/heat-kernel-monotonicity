/-
Identify the actual fiber upstairs by lifting geodesics from each period.
-/
import PolarHeat.UniversalCoroot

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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem Restricted.fiber_of_lifts {Y : Type} [TopologicalSpace Y] {p : Y → X}
    {r : X → X} (d : FlatLift p (q.expo ∘ q.J.axis) r (corootSpan Q)) :
    ∃ e : (Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃ {y // p y = q.expo 0},
      ∀ v : Λ, (e (((corootSpan Q).comap Λ.subtype).mkQ v)).val = d.axis v := by
  let K := (corootSpan Q).comap Λ.subtype
  choose a ha using K.mkQ_surjective
  have hp (v : Λ) : p (d.axis v) = q.expo 0 := (d.projects v).trans ((q.periods v).mpr v.property)
  let f : (Λ ⧸ K) → {y // p y = q.expo 0} := fun b => ⟨_,hp (a b)⟩
  have he (v w : Λ) : d.axis v = d.axis w ↔ K.mkQ v = K.mkQ w :=
    (d.same _ _).trans (Submodule.Quotient.eq K).symm
  have hm (v : Λ) : (f (K.mkQ v)).val = d.axis v := (he _ _).mpr (ha _)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hm⟩
  · intro b c h
    exact (ha b).symm.trans (((he (a b) (a c)).mp (congrArg Subtype.val h)).trans (ha c))
  rintro ⟨y,hy⟩
  obtain ⟨v,rfl⟩ := d.through y (by simpa only [Function.comp_apply,map_zero] using hy)
  have hv := (q.periods v).mp ((d.projects v).symm.trans hy)
  exact ⟨_,Subtype.ext (hm ⟨v,hv⟩)⟩

end
end PolarHeat.Riemann
