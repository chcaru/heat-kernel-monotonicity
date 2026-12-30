/-
The common affine edge in trace-zero coordinates, its width and its centered parameter.
-/
import PolarHeat.CyclicTable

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

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

def track (e : Fin n → V) (i j) (u : ℝ) := -e i - ((n:ℝ)*u-1) • e j

def middlePoint (n : ℕ) : ℝ := 1/((n:ℝ)-1)

lemma through (i j : Fin n) (e : Fin n → V) (u : ℝ) (h : 4 ≤ n) :
    track e i j (middlePoint n + u) = point e i j + u • direction e j := by
  have ht : (n:ℝ)*middlePoint n - 1 = middlePoint n := by
    have hh : (4:ℝ) ≤ n := by exact_mod_cast h
    have : 0 < (n:ℝ)-1 := by linarith
    unfold middlePoint
    field_simp
    ring
  rw [track,mul_add,add_sub_right_comm,ht]
  unfold direction point middlePoint
  module

namespace Frame
variable (h : Frame r e)
include h

lemma entry_track (i j k : Fin n) (u : ℝ) :
    atIndex r e (track e i j u) k = u - (if k=i then 1 else 0) -
      (if k=j then n*u-1 else 0) := by
  rw [atIndex,track,inner_sub_right,inner_neg_right,real_inner_smul_right]
  change -atIndex r e (e i) k - _ * atIndex r e (e j) k = _
  rw [h.gram,h.gram]
  have := h.size
  split_ifs <;> field_simp <;> ring

lemma along (hij : i ≠ j) (u : ℝ) (hp : 0 ≤ n*u-1) (hu : n*u-1 ≤ 1) :
    InCell (coroots e) (track e i j u) ∧
    (∀ k, atIndex r e (track e i j u) k ≤ u) ∧
    (∀ k, k ≠ i → k ≠ j → atIndex r e (track e i j u) k = u ∧
      atIndex r e (track e i j u) k - atIndex r e (track e i j u) i = 1) := by
  refine ⟨h.line_cell hij ⟨hp,hu⟩,?_,?_⟩
  · intro k
    rw [h.entry_track]
    split_ifs <;> linarith
  intro k hk hl
  rw [h.entry_track,h.entry_track,if_neg hk,if_neg hl,if_pos rfl,if_neg hij]
  constructor <;> ring

end Frame
end
end PolarHeat.TypeA
