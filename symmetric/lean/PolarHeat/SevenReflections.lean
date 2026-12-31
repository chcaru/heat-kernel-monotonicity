/-
All root reflections act on the actual weights with integral pairing.
-/
import PolarHeat.SevenRoots
import PolarHeat.SevenIntegrality

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma root_node (hx : x ∈ roots a) :
    ∀ y ∈ nodes a, ∃ k : ℤ, ⟪x,y⟫ = (k:ℝ) ∧ y - (k:ℝ) • x ∈ nodes a := by
  obtain ⟨l,hl,rfl⟩ := hx
  induction hl with
  | start =>
    intro y hy
    rw [vertex_value]
    obtain ⟨b,hb⟩ := node_integral g hy 0
    exact ⟨b,hb,by simpa [reflection,hb] using node_step g hy 0⟩
  | @step l h i ih =>
    intro y hy
    obtain ⟨k,hk,hr⟩ := ih _ (node_step g hy i)
    have he := node_step g hr i
    rw [reflection_linear,reflection_self one_pos (g.self i),g.reflect] at he
    refine ⟨k,?_,he⟩
    rw [← g.reflect,← hk,← reflection_inner one_pos (g.self i) (combine a l)
      (reflection 1 (a i) y),reflection_self one_pos (g.self i)]

end
end PolarHeat.Seven
