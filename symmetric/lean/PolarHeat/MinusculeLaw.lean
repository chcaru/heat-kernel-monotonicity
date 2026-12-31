/-
Root strings on the 56 weights have at most one edge. Addition is possible exactly at pairing minus one.
-/
import PolarHeat.SevenReflections

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma minuscule (hx : x ∈ roots a) (hy : y ∈ nodes a) :
    ⟪x,y⟫ = -1 ∨ ⟪x,y⟫ = 0 ∨ ⟪x,y⟫ = 1 := by
  obtain ⟨b,hb,-⟩ := root_node g hx y hy
  have t := abs_real_inner_le_norm x y
  have e := sq_le_sq₀ (abs_nonneg ⟪x,y⟫) (by positivity : 0 ≤ ‖x‖ * ‖y‖)
  have f := e.mpr t
  rw [sq_abs,mul_pow,root_size g hx,node_size g hy,hb] at f
  have h : -2 < b ∧ b < 2 := by
    exact_mod_cast (show (-2:ℝ) < b ∧ (b:ℝ) < 2 by constructor <;> nlinarith)
  rw [hb]
  obtain ⟨h₁,h₂⟩ := h
  interval_cases b <;> norm_num

lemma node_add (hx : x ∈ roots a) (hy : y ∈ nodes a) :
    y+x ∈ nodes a ↔ ⟪x,y⟫ = -1 := by
  constructor
  · intro h
    have t := node_size g h
    rw [norm_add_sq_real,real_inner_comm x y,node_size g hy,root_size g hx] at t
    linarith
  intro e
  obtain ⟨b,hb,h⟩ := root_node g hx y hy
  rwa [← hb,e,neg_smul,one_smul,sub_neg_eq_add] at h

lemma node_sub (hx : x ∈ roots a) (hy : y ∈ nodes a) :
    y-x ∈ nodes a ↔ ⟪x,y⟫ = 1 := by
  rw [sub_eq_add_neg,node_add g (root_neg hx) hy,inner_neg_left,neg_inj]

end
end PolarHeat.Seven
