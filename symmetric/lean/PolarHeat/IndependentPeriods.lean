/-
Independent choices of period components after the geometric splitting
test. The projection is characterized by its inner products.
-/
import PolarHeat.CouplingTheorem

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}


abbrev Piece (R : ι → Factor V) (L : Submodule ℤ V) := ↥(sectors R L)

instance piece_finite (R : ι → Factor V) (L : Submodule ℤ V) :
    Fintype (Piece R L) := (finite_sectors R L).fintype

def Same (S : Submodule ℝ V) (x y : V) : Prop := ∀ v ∈ S, ⟪v,x⟫ = ⟪v,y⟫

namespace Decomposition
variable (d : Decomposition R L)
include d

omit [Fintype ι] in
lemma project (hz : z ∈ L) (s : Piece R L) :
    ∃ w ∈ within L s.val, Same s.val z w := by
  have he : z ∈ ⨆ b : Piece R L, within L b.val := by
    rw [iSup_subtype]
    exact d.periods.le hz
  refine Submodule.iSup_induction _ (motive := fun x => ∃ w ∈ within L s.val, Same s.val x w)
    he ?_ ?_ ?_
  · intro b y hy
    by_cases hb : s = b
    · subst b; exact ⟨y,hy,fun _ _ => rfl⟩
    refine ⟨0,Submodule.zero_mem _,fun v hv => ?_⟩
    rw [inner_zero_right]
    exact d.orthogonal _ s.property _ b.property (fun e => hb (Subtype.ext e)) _ hv _ hy.2
  · exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  · intro y z hy hz
    obtain ⟨a,ha,h₁⟩ := hy
    obtain ⟨b,hb,h₂⟩ := hz
    refine ⟨a+b,Submodule.add_mem _ ha hb,fun v hv => ?_⟩
    rw [inner_add_right,inner_add_right,h₁ v hv,h₂ v hv]

lemma combine {z : Piece R L → V} (hz : ∀ i, z i ∈ within L i.val) :
    (∑ i,z i) ∈ L ∧ ∀ i, Same i.val (∑ j,z j) (z i) := by
  refine ⟨L.sum_mem fun i _ => (hz i).1,?_⟩
  intro i v hv
  rw [inner_sum,sum_eq_single i]
  · intro j _ he
    exact d.orthogonal _ i.property _ j.property (fun e => he (Subtype.ext e.symm)) _ hv _ (hz j).2
  simp

end Decomposition
end
end PolarHeat.Deck
