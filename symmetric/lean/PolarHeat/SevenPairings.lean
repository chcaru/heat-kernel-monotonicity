/-
All nonparallel root angles and the integral root sum rule.
-/
import PolarHeat.SevenEdges

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma root_angle (hx : x ∈ roots a) (hy : y ∈ roots a) (h : x ≠ y) (e : x ≠ -y) :
    ⟪x,y⟫ = -1 ∨ ⟪x,y⟫ = 0 ∨ ⟪x,y⟫ = 1 := by
  obtain ⟨b,hb,-⟩ := g.reflection_closed (o := 0) hx y hy
  rw [mul_one] at hb
  have s := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have t := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e))
  rw [norm_sub_sq_real,root_size g hx,root_size g hy,hb] at s
  rw [sub_neg_eq_add,norm_add_sq_real,root_size g hx,root_size g hy,hb] at t
  have h₁ : -2 < b := by exact_mod_cast (show (-2:ℝ) < b by linarith)
  have h₂ : b < 2 := by exact_mod_cast (show (b:ℝ) < 2 by linarith)
  rw [hb]
  interval_cases b <;> norm_num

lemma root_sum (hx : x ∈ roots a) (hy : y ∈ roots a) :
    x+y ∈ roots a ↔ ⟪x,y⟫ = -1 := by
  refine ⟨fun h => ?_,root_add g hx hy⟩
  have t := root_size g h
  rw [norm_add_sq_real,root_size g hx,root_size g hy] at t
  linarith

end
end PolarHeat.Seven
