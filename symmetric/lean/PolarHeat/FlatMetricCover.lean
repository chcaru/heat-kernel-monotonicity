/-
The marked exponential itself is the metric universal covering map in a flat piece.
-/
import PolarHeat.EmptyRoots
import PolarHeat.CompactModel
import PolarHeat.UniformLocalCover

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

variable {a : V → X} (m : Marked X Q Λ a)
include m

theorem Marked.euclidean [IsEmpty ι] : Covering a := by
  obtain ⟨B,_,_,_,_,_,s,q,rfl⟩ := m
  haveI := s.compact
  obtain ⟨g,-,he,_⟩ := q.presentation s
  haveI := g.discrete
  have hu : Function.Surjective q.expo := fun x => by
    obtain ⟨v,hv,-⟩ := q.shortest s x
    exact ⟨v,hv⟩
  have hg : Function.Surjective g.T.chart := by
    rw [he]; exact hu.comp (axis_surjective_of_empty q.J)
  rw [← he]
  refine ⟨hg,normed_joined,g.M.joining,g.M.r,g.M.positive,?_,?_⟩
  · intro v w h
    rw [dist_eq_norm] at h ⊢
    exact g.M.small _ _ g.T.mem _ _ h
  intro v x h
  obtain ⟨w,rfl⟩ := hg x
  obtain ⟨u,hp,hc⟩ := short_lift (proj Λ (w-v))
  have hu : g.T.chart (u+v) = g.T.chart w := by
    have hz := proj_eq.mp hp
    have hs := g.M.period _ _ g.T.mem w _ hz
    rwa [show w - (w-v-u) = u+v by abel] at hs
  refine ⟨u+v,hu,?_⟩
  have hm := g.M.distance (g.complete v) (w-v)
  rw [add_sub_cancel] at hm
  rwa [dist_comm,dist_eq_norm,add_sub_cancel_right,← cell_dist.mp hc,hp,← hm]
end
end PolarHeat.Riemann
