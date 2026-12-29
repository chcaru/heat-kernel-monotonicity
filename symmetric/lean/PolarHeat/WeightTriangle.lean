/-
A three-sheet contact for the full weight lattice. First reduce any nearest period to one or two entries.
-/
import PolarHeat.TypeAShort

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


def triangle (e : Fin n → V) (i j : Fin n) :=
  ((1+1/(n:ℝ))/2) • e i + ((1-1/(n:ℝ))/2) • e j

namespace Frame

variable (h : Frame r e)
include h

lemma reciprocals : 0 < 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1/4 :=
  ⟨one_div_pos.mpr h.size,one_div_le_one_div_of_le (by norm_num) h.rank_real⟩

lemma triangle_width (hij : i ≠ j) (k l) : ⟪root r e k l,triangle e i j⟫ < 1 := by
  rw [triangle,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    h.root_value,h.root_value]
  obtain ⟨hp,hu⟩ := h.reciprocals
  split_ifs <;> first | linarith | grind

lemma small_shift (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (hx : ∀ k l, ⟪root r e k l,x⟫ < 1) (hz : Nearest L x z) (hn : z ≠ 0) :
    ∃ s : Finset (Fin n), 0 < s.card ∧ s.card < n ∧ z = vertex e s := by
  have he : InCell (coroots e) (x-z) :=
    cell_iff.mpr fun _ hu => cell_iff.mp hz.translate _ (lo hu)
  apply h.subset_value (hi hz.1) _ hn
  apply h.short (hi hz.1)
  intro k l
  have hb := h.q_width he l k
  rw [inner_sub_right,diff,diff] at hb
  have hu := hx k l
  rw [diff] at hu ⊢
  linarith

lemma triangle_pair (i j : Fin n) (s : Finset (Fin n)) :
    2*⟪triangle e i j,vertex e s⟫ =
      r * (((1+1/(n:ℝ)) * (if i ∈ s then 1 else 0) +
        (1-1/(n:ℝ)) * (if j ∈ s then 1 else 0)) - 2*s.card/(n:ℝ)) := by
  rw [triangle,inner_add_left,real_inner_smul_left,real_inner_smul_left,h.value,h.value,
    h.entry,h.entry]
  ring

end Frame
end
end PolarHeat.TypeA
