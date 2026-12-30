/-
Only opposite ends of the diagram give equality in the combined lower bound.
-/
import PolarHeat.LayerCost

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

def Pair (r : ℝ) (e : Fin n → V) (x : V) := ∃ i j, i ≠ j ∧ x = root r e i j

namespace Frame
variable (h : Frame r e)
include h

lemma ends (i j : Fin n) :
    r * ⟪rescale r (e i),rescale r (e j)⟫ = (if i = j then 1 else 0) - 1/(n:ℝ) := by
  rw [← h.gram]
  unfold atIndex
  conv_lhs =>
    rhs
    rhs
    unfold rescale
  rw [real_inner_smul_right,mul_inv_cancel_left₀ h.pos.ne']

lemma ends_ne (i j : Fin n) :
    r * ⟪rescale r (e i),rescale r (e j)⟫ ≠ 1/(n:ℝ) := by
  rw [h.ends]
  have he : 1/(n:ℝ) < 1/2 := (div_lt_div_iff₀ h.size two_pos).mpr (by linarith [h.rank_real])
  split <;> linarith [one_div_pos.mpr h.size]

lemma ends_eq (he : r * ⟪rescale r (e i),-rescale r (e j)⟫ = 1/(n:ℝ)) :
    Pair r e (rescale r (e i) + -rescale r (e j)) := by
  rw [inner_neg_right,mul_neg,h.ends] at he
  exact ⟨i,j,fun h => by rw [if_pos h] at he; linarith,
    by simp [root,rescale,sub_eq_add_neg]⟩

lemma opposite (hx : ∃ i, x = rescale r (e i) ∨ x = -rescale r (e i))
    (hy : ∃ i, y = rescale r (e i) ∨ y = -rescale r (e i))
    (he : r * ⟪x,y⟫ = 1/(n:ℝ)) : Pair r e (x+y) := by
  obtain ⟨i,hi|hi⟩ := hx <;> obtain ⟨j,hj|hj⟩ := hy <;> subst x y
  · exact (h.ends_ne _ _ he).elim
  · exact h.ends_eq he
  · rw [real_inner_comm] at he
    rw [add_comm]
    exact h.ends_eq he
  rw [inner_neg_left,inner_neg_right,neg_neg] at he
  exact (h.ends_ne _ _ he).elim

end Frame
end
end PolarHeat.TypeA
