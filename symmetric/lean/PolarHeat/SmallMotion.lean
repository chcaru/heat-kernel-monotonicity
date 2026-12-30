/-
Uniformly close paths are homotopic relative to their endpoints.
-/
import Mathlib.Topology.Homotopy.Lifting

open Filter Topology Set Function
open scoped Topology unitInterval

namespace PolarHeat
noncomputable section

variable {X : Type} [MetricSpace X] {Z : Type} [TopologicalSpace Z] {x y : X}

abbrev NearPair (X : Type) [MetricSpace X] (r : ℝ) := {z : X × X // dist z.1 z.2 ≤ r}

/-- Continuous interpolation of uniformly close points, stationary on the diagonal. -/
structure SmallMotion (X : Type) [MetricSpace X] where
  r : ℝ
  pos : 0 < r
  move : NearPair X r × I → X
  continuous : Continuous move
  start : ∀ z, move (z,0) = z.val.1
  finish : ∀ z, move (z,1) = z.val.2
  stationary : ∀ z, z.val.1 = z.val.2 → ∀ t, move (z,t) = z.val.1

namespace SmallMotion

variable (m : SmallMotion X)
include m

theorem close (a b : Path x y) (h : ∀ t, dist (a t) (b t) ≤ m.r) : a.Homotopic b := by
  let f : I → NearPair X m.r := fun t => ⟨(a t,b t),h t⟩
  have hc : Continuous f := (a.continuous.prodMk b.continuous).subtype_mk _
  refine ⟨⟨⟨⟨fun p => m.move (f p.2,p.1),m.continuous.comp
    ((hc.comp continuous_snd).prodMk continuous_fst)⟩,
    fun t => m.start (f t),fun t => m.finish (f t)⟩,?_⟩⟩
  rintro t s (rfl|he)
  · exact m.stationary (f 0) (a.source.trans b.source.symm) t
  rw [Set.mem_singleton_iff.mp he]
  exact m.stationary (f 1) (a.target.trans b.target.symm) t

end SmallMotion
end
end PolarHeat
