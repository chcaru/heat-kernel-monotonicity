/-
A compact product cover at every marked maximal flat, with exactly the pure flat periods and coroots.
-/
import PolarHeat.CompactModel
import PolarHeat.MatchingFactors
import PolarHeat.MatchedCompactCover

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

include q s

set_option maxHeartbeats 1050000 in
theorem Restricted.compact_product :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (a : V ≃ₗᵢ[ℝ] W) (m : CompactModel X P L),
      Nonempty (JacobiFrame.RootMatch Q P a) ∧ (∀ x, x ∈ Λ ↔ a x ∈ L) ∧
      (∀ x, q.expo (q.J.axis x) = m.p (m.axis (a x))) := by
  obtain ⟨g,_,_,hc,_,_⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,w,tr,_⟩ := Deck.sheets hc.central
  obtain ⟨Y,_,_,_,p,sy,c,R,⟨d⟩⟩ := q.period_cover s le_sup_left tr
  obtain ⟨r,hr⟩ := q.lift_presentation c d
  obtain ⟨W,_,_,_,J,_,P,L,a,u,⟨t⟩,hl,ha,_,⟨b⟩⟩ := r.matching_factors sy rfl
  obtain ⟨S⟩ := sy.reflections
  obtain ⟨h⟩ := u.central_action sy S
  obtain ⟨D,hD,_⟩ := u.classify_cover sy S h s c.metric
  obtain ⟨v,-,hv⟩ := hD.flat
  have h₀ (x) : q.expo (q.J.axis x) = p (u.expo (u.J.axis (a x))) := by
    rw [← ha]
    exact (d.projects x).symm.trans (congrArg p (congrFun hr x).symm)
  have ee (x) : x ∈ Λ ↔ a x ∈ D := by
    rw [← q.periods,← v.periods]
    have h1 := congrFun hv (a x)
    have h2 := congrFun hv 0
    simp only [Function.comp_apply,map_zero] at h1 h2
    rw [h₀,h1,h2]
    simpa only [map_zero] using
      (iff_of_eq (congrArg (fun z => p (u.expo (u.J.axis (a x))) = z) (h₀ 0)))
  have eq := t.compact_match hl ee h.central hD.lower
  let z := u.expo ∘ u.J.axis
  have hu : Riemann.Marked Y P L z :=
    ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,sy,u,rfl⟩
  let m : CompactModel X P D :=
    ⟨Y,inferInstance,p,z,eq ▸ hu,
      ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,v,hv.symm⟩,
      c.metric,eq ▸ b⟩
  exact ⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,P,D,a,m,⟨t⟩,ee,h₀⟩
end
end PolarHeat.Riemann
