/-
Root count and dimension in the metric presentation.
-/
import PolarHeat.SevenIrreducible
import PolarHeat.PhysicalPulse

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma positive_card : Fintype.card Positive = 63 := by
  let u : Positive ≃ ↥(E7.roots.toFinset) :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Fintype.card_congr u,Fintype.card_coe,List.toFinset_card_of_nodup
    (List.Nodup.of_append_right orbits7.roots.once)]
  have h := Diagram.counts.2.2.2.2.1
  simp only [Exceptional.full,List.length_append,List.length_reverse,List.length_map] at h
  omega

lemma rank (g : Diagram 1 a) : Module.finrank ℝ V = 7 := by
  have hl : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro f h i
    have t := congrArg (fun z => ⟪z,weights E7 a i⟫) h
    simpa [sum_inner,real_inner_smul_left,(g.frame checked7 orbits7).pair] using t
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hl g.span.ge),Fintype.card_fin]

end
end PolarHeat.Seven
