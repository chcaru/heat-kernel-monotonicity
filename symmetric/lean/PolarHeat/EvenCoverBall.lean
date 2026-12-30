/-
Small balls map bijectively onto balls, including when the total space is noncompact.
-/
import PolarHeat.CoverSubmetry

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat
noncomputable section

namespace Covering
variable {A X Y : Type} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {p : A → X} {q : X → Y} (c : Covering p)
include c

theorem injective_ball : ∃ r > 0, ∀ a : A, InjOn p (ball a r) := by
  obtain ⟨r,hr,he,_⟩ := c.charts
  refine ⟨r/2,half_pos hr,fun a b hb d hd h => dist_eq_zero.mp ?_⟩
  have hl : dist b d < r := by
    rw [mem_ball] at hb hd
    linarith [dist_triangle_right b d a]
  rw [← he b d hl,h,dist_self]

theorem fiber_discrete (x : X) : DiscreteTopology {a // p a = x} := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  obtain ⟨r,hr,he⟩ := c.injective_ball
  intro a ha
  refine ⟨ball a r,isOpen_ball,eq_singleton_iff_unique_mem.mpr
    ⟨⟨mem_ball_self hr,ha⟩,fun b hb => he a hb.1 (mem_ball_self hr) ?_⟩⟩
  exact (show p b = x from hb.2).trans (show p a = x from ha).symm

theorem surj_ball (a : A) (r : ℝ) : SurjOn p (ball a r) (ball (p a) r) := by
  intro x hx
  obtain ⟨b,hb,he⟩ := c.lift a x
  exact ⟨b,by rwa [mem_ball,dist_comm,he,dist_comm],hb⟩

end Covering
end
end PolarHeat
