/-
A metric covering preserves open balls by taking nearest lifts. Metric coverings compose.
-/
import PolarHeat.LocalProjection

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat
noncomputable section

namespace Covering
variable {A X Y : Type} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {p : A → X} {q : X → Y} (c : Covering p)
include c

theorem open_map : IsOpenMap p := by
  intro U hu
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu a ha
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨b,hb,he⟩ := c.lift a x
  exact ⟨b,hs (by rwa [mem_ball,dist_comm,he,dist_comm]),hb⟩

theorem cont : Continuous p :=
  LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K:=1)
    (fun a b => by simpa using c.short a b))

theorem comp (d : Covering q) : Covering (q ∘ p) := by
  obtain ⟨r,hr,hu,_⟩ := c.charts
  obtain ⟨s,hs,hv,_⟩ := d.charts
  refine ⟨d.onto.comp c.onto,c.upstairs,d.downstairs,min r s,lt_min hr hs,?_,?_⟩
  · intro a b he
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
    exact (hv _ _ ((c.short _ _).trans_lt h₂)).trans (hu _ _ h₁)
  intro a y hy
  obtain ⟨x,hx,he⟩ := d.lift (p a) y
  obtain ⟨b,hb,hf⟩ := c.lift a x
  exact ⟨b,by rw [Function.comp_apply,hb,hx],by rw [hf,he]; exact hy⟩

end Covering
end
end PolarHeat
