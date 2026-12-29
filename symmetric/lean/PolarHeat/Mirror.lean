/-
An inward normal n and a scalar k specify reflection across
2⟪n,x⟫ = k‖n‖². The chamber is on the greater side.
-/
import PolarHeat.Quotient
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Mirror (V : Type) where
  n : V
  k : ℝ

namespace Mirror

def cut (w : Mirror V) : ℝ := w.k * ‖w.n‖ ^ 2 / 2

def linear (w : Mirror V) := (ℝ ∙ w.n)ᗮ.reflection

def flip (w : Mirror V) (x : V) : V := w.linear x + w.k • w.n

def tangent (w : Mirror V) (v : V) : V := v - (⟪w.n,v⟫ / ‖w.n‖ ^ 2) • w.n

def Holds (w : Mirror V) (x : V) : Prop := w.cut ≤ ⟪w.n,x⟫

def Allowed (w : Mirror V) (L : Submodule ℤ V) : Prop :=
  (w.k = 0 ∨ w.k = -1 ∧ w.n ∈ L) ∧ ∀ z ∈ L, w.linear z ∈ L

variable (w : Mirror V) (x v : V)

lemma linear_eq : w.linear x = x - (2 * ⟪w.n,x⟫ / ‖w.n‖ ^ 2) • w.n := by
  rw [linear, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul, neg_sub]
  rw [mul_div_assoc, mul_smul, two_smul]

lemma flip_eq : w.flip x = x + ((2 * (w.cut - ⟪w.n,x⟫)) / ‖w.n‖ ^ 2) • w.n := by
  by_cases hn : w.n = 0
  · simp [flip, linear_eq, hn]
  have hp : 0 < ‖w.n‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  have he : 2 * (w.cut - ⟪w.n,x⟫) / ‖w.n‖ ^ 2 =
      w.k - 2 * ⟪w.n,x⟫ / ‖w.n‖ ^ 2 := by
    unfold cut
    field_simp
  rw [flip, linear_eq, he, sub_smul]
  abel

lemma fixes (h : ⟪w.n,x⟫ = w.cut) : w.flip x = x := by
  rw [w.flip_eq, h]
  simp

lemma tangent_mid : w.tangent v = (2⁻¹ : ℝ) • (v + w.linear v) := by
  rw [tangent, linear_eq, mul_div_assoc, mul_smul, two_smul]
  module

lemma tangent_drop (h : ⟪w.n,v⟫ ≠ 0) : ‖w.tangent v‖ < ‖v‖ := by
  have hn : w.n ≠ 0 := by intro hz; simp [hz] at h
  let d := ⟪w.n,v⟫ / ‖w.n‖ ^ 2
  have hd : d ≠ 0 := div_ne_zero h (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have he : d * ‖w.n‖ ^ 2 = ⟪w.n,v⟫ := div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have ho : ⟪v - d • w.n,d • w.n⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, real_inner_comm v w.n, sub_self, mul_zero]
  have eq := norm_add_sq_real (v - d • w.n) (d • w.n)
  rw [sub_add_cancel, ho] at eq
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖v - d • w.n‖ ^ 2 < _
  linarith [pow_pos (norm_pos_iff.mpr (smul_ne_zero hd hn)) 2]

lemma flip_advance {c : V} (hc : 0 < ⟪w.n,c⟫) (hx : ¬ w.Holds x) :
    ⟪x,c⟫ < ⟪w.flip x,c⟫ := by
  have hn : w.n ≠ 0 := by intro hz; simp [hz] at hc
  rw [flip_eq, inner_add_left, real_inner_smul_left]
  exact lt_add_of_pos_right _ (mul_pos (div_pos (mul_pos two_pos
    (sub_pos.mpr (not_le.mp hx))) (pow_pos (norm_pos_iff.mpr hn) _)) hc)

end Mirror
end
end PolarHeat
