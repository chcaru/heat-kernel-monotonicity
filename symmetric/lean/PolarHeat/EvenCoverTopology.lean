/-
Metric coverings in the proof give actual topological covering spaces, without compactness upstairs.
-/
import PolarHeat.EvenCoverBall
import PolarHeat.UniformCover

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat
noncomputable section

namespace Covering
variable {A X Y : Type} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    {p : A → X} {q : X → Y} (c : Covering p)
include c

theorem isCoveringMap : IsCoveringMap p := by
  classical
  let F := fun x => {a // p a = x}
  haveI : ∀ x, DiscreteTopology (F x) := c.fiber_discrete
  obtain ⟨r,hr,hi⟩ := c.injective_ball
  suffices h : ∀ x, ∃ t : Bundle.Trivialization (F x) p, x ∈ t.baseSet by
    choose t ht using h
    exact IsCoveringMap.mk p F t ht
  intro x
  obtain ⟨b,hb⟩ := c.onto x
  haveI : Nonempty (F x) := ⟨⟨b,hb⟩⟩
  haveI : Nonempty (X → A) := ⟨fun _ => b⟩
  let U : F x → Set A := fun a => ball a.val r
  have hs (a : F x) : SurjOn p (U a) (ball x r) := by
    simpa only [a.property] using c.surj_ball a.val r
  have ho (a : F x) {W : Set X} (hw : W ⊆ ball x r) :
      IsOpen W ↔ IsOpen (p ⁻¹' W ∩ U a) := by
    refine ⟨fun h => (h.preimage c.cont).inter isOpen_ball,fun h => ?_⟩
    have he := c.open_map _ h
    rw [image_preimage_inter,(Set.inter_eq_self_of_subset_left
      (hw.trans (hs a)))] at he
    exact he
  have hd : Pairwise (Disjoint on U) := by
    intro a d h
    apply Set.disjoint_left.mpr
    intro z ha he
    exact h (Subtype.ext (hi z (mem_ball'.mp ha) (mem_ball'.mp he)
      (a.property.trans d.property.symm)))
  have hu : p ⁻¹' ball x r ⊆ ⋃ i, U i := by
    intro a ha
    obtain ⟨d,hd,he⟩ := c.lift a x
    exact mem_iUnion.mpr ⟨⟨d,hd⟩,by change dist a d < r; rwa [he]⟩
  exact ⟨IsOpen.trivializationDiscrete U _ isOpen_ball ho (fun a => hi _) hs hd hu,
    mem_ball_self hr⟩

end Covering
end
end PolarHeat
