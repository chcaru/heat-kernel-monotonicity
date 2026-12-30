/-
Translate the global metric covering criterion into the manifold definition of a local cover.
-/
import PolarHeat.EvenCoverTopology

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat
noncomputable section

namespace Covering
variable {A X Y : Type} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {p : A → X} {q : X → Y} (c : Covering p)
include c

theorem localCover : Riemann.LocalCover p := by
  obtain ⟨r,hr,he,_⟩ := c.charts
  refine ⟨c.onto,c.isCoveringMap,fun a => ⟨r/2,half_pos hr,?_⟩⟩
  intro b hb d hd
  apply he
  rw [mem_ball] at hb hd
  linarith [dist_triangle_right b d a]

end Covering
end
end PolarHeat
