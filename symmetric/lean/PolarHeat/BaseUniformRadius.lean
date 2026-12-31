/-
Compactness downstairs gives a uniform metric radius for a possibly noncompact universal cover.
-/
import PolarHeat.GeodesicNeighborhood

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace LocalCover
variable [SimplyConnectedSpace A] [CompactSpace X] (c : LocalCover p)
    (j : PolarHeat.Joined A)
include c j

theorem base_uniform : ∃ r > 0, LocalMetric p r := by
  classical
  haveI := joined_local j
  choose d hd he using c.2.2
  let U := fun a => p '' ball a (d a/2)
  have ho : ∀ a, IsOpen (U a) := fun _ => c.2.1.isOpenMap _ isOpen_ball
  have hc : univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨a,rfl⟩ := c.1 x
    exact mem_iUnion.mpr ⟨a,a,mem_ball_self (half_pos (hd a)),rfl⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ F, r < d i/2 :=
    F.eventually_all.mpr fun i _ => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (hd i)))
  obtain ⟨r,hr,hs⟩ := (Eventually.and eventually_mem_nhdsWithin hsmall).exists
  refine ⟨r,hr,fun x y hy => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF (mem_univ (p x)))
  obtain ⟨hi',a,ha,ha'⟩ := mem_iUnion.mp hi
  obtain ⟨g,hx,hg⟩ := c.homogeneous j x a ha'
  have hu : dist (g x) i < d i/2 := by rw [hx]; exact ha
  have hv : dist (g y) i < d i := by
    have hu' := g.dist_eq x y
    linarith [hs i hi',dist_triangle_left (g y) i (g x)]
  rw [← hg x,← hg y,he i _ (mem_ball.mpr (by linarith [hd i])) _ hv,g.dist_eq]

end LocalCover

end
end PolarHeat.Riemann
