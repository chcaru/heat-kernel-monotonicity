/-
Uniqueness of compact simply connected metric covers with intrinsic geodesic distance.
-/
import PolarHeat.LiftedIsometry
import Mathlib.Topology.Homotopy.Lifting

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

namespace LocalCover

open Set Metric
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : Y → X}
    [CompactSpace Y] (c : LocalCover p)
include c

variable {Z : Type} [MetricSpace Z] [CompactSpace Z] {r : Z → X}
    (d : LocalCover r)
include d

omit [CompactSpace Z] in
theorem compare (f : Y ≃ₜ Z) (he : r ∘ f = p) : LocalCover f := by
  refine ⟨f.surjective,isLocalHomeomorph_iff_isCoveringMap.mp f.isLocalHomeomorph,?_⟩
  intro y
  obtain ⟨a,ha,h⟩ := c.2.2 y
  obtain ⟨b,hb,g⟩ := d.2.2 (f y)
  obtain ⟨t,ht,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds y ha)
      (f.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hb)))
  refine ⟨t,ht,fun u hu v hv => ?_⟩
  rw [← g _ (hs hu).2 _ (hs hv).2,show r (f u) = p u from congrFun he _,
    show r (f v) = p v from congrFun he _,h _ (hs hu).1 _ (hs hv).1]

variable [SimplyConnectedSpace Y] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Y] [LocallyPathConnectedSpace Z]

omit [CompactSpace Y] [CompactSpace Z] in
theorem homeo : ∃ f : Y ≃ₜ Z, r ∘ f = p := by
  let a := Classical.arbitrary Y
  obtain ⟨b,hb⟩ := d.1 (p a)
  obtain ⟨f,⟨hf,he⟩,-⟩ := d.2.1.existsUnique_continuousMap_lifts ⟨p,c.2.1.continuous⟩ a b hb
  obtain ⟨g,⟨hg,hj⟩,-⟩ := c.2.1.existsUnique_continuousMap_lifts ⟨r,d.2.1.continuous⟩ b a hb.symm
  change r ∘ f = p at he
  change p ∘ g = r at hj
  have h₁ : g ∘ f = id := c.2.1.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
    (by rw [← Function.comp_assoc,hj,he,Function.comp_id]) a (by simp [hf,hg])
  have h₂ : f ∘ g = id := d.2.1.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
    (by rw [← Function.comp_assoc,he,hj,Function.comp_id]) b (by simp [hf,hg])
  exact ⟨⟨⟨f,g,congrFun h₁,congrFun h₂⟩,f.continuous,g.continuous⟩,he⟩

theorem unique (hy : PolarHeat.Joined Y) (hz : PolarHeat.Joined Z) : Nonempty (Y ≃ᵢ Z) := by
  obtain ⟨f,he⟩ := c.homeo d
  have hf := (c.compare d f he).covering hz hy
  refine ⟨f.toEquiv,Isometry.of_dist_eq fun a b => ?_⟩
  obtain ⟨z,hz,hd⟩ := hf.lift a (f b)
  rw [f.injective hz] at hd
  exact hd.symm

end LocalCover
end
end PolarHeat.Riemann
