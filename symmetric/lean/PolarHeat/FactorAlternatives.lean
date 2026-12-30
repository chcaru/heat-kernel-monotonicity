/-
Construct the simply connected leaf and its central action from the period test and the intrinsic geometry.
-/
import PolarHeat.UniversalLeaf
import PolarHeat.IntrinsicCentralAction

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

variable (m : Marked X Q Λ a)
include m

theorem Marked.flat_leaf [IsEmpty ι] : Nonempty (UniversalLeaf X Q a) := by
  exact ⟨⟨V,inferInstance,id,a,m.euclidean,fun _ => rfl,inferInstance,
    Or.inl ⟨inferInstance,isometry_id,Function.surjective_id⟩,
    PointReflections.euclidean,PointReflections.flat,translations Q⟩⟩

theorem Marked.curved_leaf (hc : RootConnected Q) (he : Λ = corootSpan Q) :
    Nonempty (UniversalLeaf X Q a) := by
  subst Λ
  obtain ⟨B,_,_,_,_,_,s,q,rfl⟩ := m
  obtain ⟨R⟩ := s.reflections
  haveI := s.compact
  obtain ⟨d⟩ := q.central_action s R
  have h : PointReflections R.s :=
    ⟨R.metric.center,R.metric.involution R.joined,R.metric.varies,
      ⟨_,R.metric.positive,R.metric.opposite⟩,fun h => R.metric.midpoint h⟩
  have c : Covering (id : X → X) :=
    ⟨Function.surjective_id,R.joined,R.joined,1,one_pos,fun _ _ _ => rfl,
      fun _ x hx => ⟨x,rfl,hx⟩⟩
  exact ⟨⟨X,inferInstance,_,id,c,fun _ => rfl,q.simply_connected s le_rfl,
    Or.inr ⟨hc,s.compact,(q.irreducible_iff s).mpr hc,
      ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,s,q,rfl⟩,
      isometry_id⟩,R.s,h,d⟩⟩
end
end PolarHeat.Riemann
