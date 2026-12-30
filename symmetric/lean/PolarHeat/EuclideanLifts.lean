/-
A fixed normal logarithm lifts the short portion of a locally Euclidean image.
-/
import PolarHeat.EuclideanImages
import PolarHeat.OrbitFirstVariation
import PolarHeat.ChordEquality


open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

structure Plane (d : q.Normal) (f : W → X) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ d.r
  base : f 0 = q.o
  equal : ∀ u ∈ ball 0 r, ∀ v ∈ ball 0 r, dist (f u) (f v) = ‖u-v‖

namespace Plane
variable (p : Plane d f r)

omit [InnerProductSpace ℝ W] in
lemma choose_radius (d : q.Normal) (h : FlatMap f) (he : f 0 = q.o) : ∃ r, Plane d f r := by
  obtain ⟨r,hr,hi⟩ := h 0
  exact ⟨_,lt_min hr d.pos,min_le_right _ _,he,fun u hu v hv =>
    hi u (ball_subset_ball (min_le_left _ _) hu) v (ball_subset_ball (min_le_left _ _) hv)⟩

def lift (d : q.Normal) (f : W → X) (u : W) := d.L (q.b (f u))

include p

omit [InnerProductSpace ℝ W] in
lemma radial (hu : u ∈ ball 0 r) : dist q.o (f u) = ‖u‖ := by
  rw [← p.base,p.equal _ (mem_ball_self p.pos) _ hu,zero_sub,norm_neg]

omit [InnerProductSpace ℝ W] in
lemma lifted (hu : u ∈ ball 0 r) : q.exp (lift d f u) = f u ∧ ‖lift d f u‖ = ‖u‖ := by
  have hl : ‖u‖ < r := by simpa [mem_ball] using hu
  obtain ⟨w,hw,h₁⟩ := q.shortest (f u)
  rw [p.radial hu] at h₁
  have he := (d.near w (by rw [h₁];exact hl.trans_le p.small)).2.1
  rw [lift,← hw,q.image,he]
  exact ⟨rfl,h₁⟩

end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
