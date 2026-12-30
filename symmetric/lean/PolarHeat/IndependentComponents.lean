/-
The full period lattice splits over every connected component of the pair graph.
-/
import PolarHeat.SingleComponent

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

variable [Fintype ι]

lemma project_word (p : Periods R L Q) (hi : isolated R i) (hz : z ∈ L) (hw : shortWord R z) :
    project R L i z ∈ L := by
  classical
  rcases hw with h|⟨j,k,he,x,y,hx,hy,rfl⟩
  · rcases project_single p hi h with h'|h' <;> simp [h',hz]
  have h : Edge R L j k := by
    refine ⟨he,?_⟩
    have hm := L.add_mem hz (L.add_mem (signed_same p hx) (signed_same p hy))
    rw [show x+y+(axis R j-x+(axis R k-y)) = axis R j + axis R k by abel] at hm
    exact hm
  have ha : j ∈ component R L i ↔ k ∈ component R L i := by
    rw [component_iff,component_iff]
    exact ⟨fun a => a.trans h.path,fun b => b.trans h.symm.path⟩
  rw [project_add,project_axis p he.left hx,project_axis p he.right hy]
  by_cases hj : j ∈ component R L i
  · rwa [if_pos hj,if_pos (ha.mp hj)]
  simp [hj,mt ha.mpr hj]

theorem independent (p : Periods R L Q) (hi : isolated R i)
    (hL : L = singlesAndPairs R L) (hz : z ∈ L) :
    project R L i z ∈ L ∧ z - project R L i z ∈ L := by
  suffices h : project R L i z ∈ L from ⟨h,L.sub_mem hz h⟩
  rw [hL] at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact project_word p hi hx.1 hx.2
  | zero => simp [project,part]
  | add _ _ _ _ a b => rw [project_add]; exact L.add_mem a b
  | smul c x _ a =>
    rw [← Int.cast_smul_eq_zsmul ℝ]
    have he : project R L i ((c:ℝ) • x) = (c:ℝ) • project R L i x := by
      simp only [project,part,real_inner_smul_right,smul_sum,smul_smul]
    rw [he,Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ a

end Flips
end
end PolarHeat.Deck
