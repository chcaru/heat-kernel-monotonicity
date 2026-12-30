/-
Construct the compact simply connected Riemannian cover when the restricted roots span.
-/
import PolarHeat.IntrinsicSimpleCover
import PolarHeat.FullCorootIndex
import PolarHeat.IntrinsicUpstairs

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

theorem Restricted.nontrivial_of_root (h : Nonempty ι) : Nontrivial X := by
  obtain ⟨g,-,-,-⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨i⟩ := h
  by_contra hn
  haveI := not_nontrivial_iff_subsingleton.mp hn
  have hm (v : V) : v ∈ Λ := (q.periods v).mp (Subsingleton.elim ..)
  let f : V → Λ := fun v => ⟨v,hm v⟩
  have hc : Continuous f := continuous_id.subtype_mk _
  exact q.nonzero i (congrArg Subtype.val ((isPreconnected_range hc).subsingleton
    (Set.mem_range_self (f := f) (Q i).a) (Set.mem_range_self 0)))

theorem Restricted.universal (hc : curved Q = ⊤) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace E Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)) (p : Y → X),
      Symmetric E Y ∧ SmoothCover E p ∧ SimplyConnectedSpace Y ∧
      Nonempty (Restricted E Y Q (corootSpan Q)) := by
  obtain ⟨g,-,-,h,-⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,w,tr⟩ := coroot_transversal h.central hc
  obtain ⟨Y,_,_,_,p,sy,c,_,⟨d⟩⟩ := q.period_cover s le_rfl tr
  obtain ⟨r,_⟩ := q.lift_presentation c d
  exact ⟨Y,inferInstance,inferInstance,inferInstance,p,sy,c,r.simply_connected sy le_rfl,⟨r⟩⟩

end
end PolarHeat.Riemann
