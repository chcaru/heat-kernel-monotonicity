/-
Each homeomorphism preserving projected distances is an isometry on the compact connected length cover.
-/
import PolarHeat.UniformCover

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace LocalCover

open Set Metric
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : Y → X}
    [CompactSpace Y] (c : LocalCover p)
include c

theorem lifted (f : Y ≃ₜ Y) (he : ∀ a b, dist (p (f a)) (p (f b)) = dist (p a) (p b)) :
    LocalCover f := by
  refine ⟨f.surjective,isLocalHomeomorph_iff_isCoveringMap.mp f.isLocalHomeomorph,?_⟩
  intro y
  obtain ⟨r,hr,hs⟩ := c.uniform
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds y (half_pos hr))
      (f.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (f y) (half_pos hr))))
  refine ⟨d,hd,fun a ha b hb => ?_⟩
  have h₁ := mem_ball.mp (h ha).1
  have h₂ := mem_ball.mp (h hb).1
  have h₃ : dist (f a) (f y) < r/2 := (h ha).2
  have h₄ : dist (f b) (f y) < r/2 := (h hb).2
  rw [← hs _ _ (by linarith [dist_triangle_right (f a) (f b) (f y)] : dist (f a) (f b) < r),
    he,hs a b (by linarith [dist_triangle_right a b y])]

theorem isometry (hy : Joined Y) (f : Y ≃ₜ Y)
    (he : ∀ a b, dist (p (f a)) (p (f b)) = dist (p a) (p b)) : Isometry f := by
  have hf := (c.lifted f he).covering hy hy
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨z,hz,hd⟩ := hf.lift a (f b)
  rw [f.injective hz] at hd
  exact hd.symm
end LocalCover
end
end PolarHeat.Riemann
