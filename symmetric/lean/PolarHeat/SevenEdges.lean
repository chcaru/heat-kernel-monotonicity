/-
Every root occurs as an actual oriented edge, by reflecting an edge at the highest weight.
-/
import PolarHeat.MinusculeLaw

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma has_edge (hx : x ∈ roots a) : ∃ y ∈ nodes a, ⟪x,y⟫ = -1 := by
  have hy : x ∈ support a E7.first := by
    rw [orbits7.support_eq,← roots_eq]
    exact hx
  obtain ⟨l,hl,rfl⟩ := hy
  clear hx
  induction hl with
  | start =>
    refine ⟨-base a,node_neg g (base_mem _),?_⟩
    rw [vertex_value,inner_neg_right,base,(g.frame checked7 orbits7).pair,if_pos rfl]
  | step _ i ih =>
    obtain ⟨y,hy,h⟩ := ih
    exact ⟨_,node_step g hy i,by rw [← g.reflect,reflection_inner one_pos (g.self i),h]⟩

lemma all_differences (hx : x ∈ roots a) : ∃ y ∈ nodes a, ∃ z ∈ nodes a, x = z-y := by
  obtain ⟨y,hy,h⟩ := has_edge g hx
  exact ⟨y,hy,y+x,(node_add g hx hy).mpr h,by abel⟩

lemma node_span {S : Submodule ℝ V} (h : ∀ x ∈ nodes a, x ∈ S) : S = ⊤ := by
  apply top_unique
  rw [← g.span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨y,hy,z,hz,e⟩ := all_differences g (root_simple a i)
  rw [e]
  exact S.sub_mem (h z hz) (h y hy)

end
end PolarHeat.Seven
