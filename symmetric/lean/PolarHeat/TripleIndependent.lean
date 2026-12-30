/-
Two distinct equal-distance bisectors through one point have independent normal vectors.
-/
import PolarHeat.Nearest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L : Submodule ℤ V} {v w q : V}

lemma Triple.no_scalar (h : Triple L q v w) (a : ℝ) : a • v ≠ w := by
  intro he
  have hn : a ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at he
    exact h.second he.symm
  have hp := (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h.first)).ne'
  have hu := h.bisectors.2
  rw [← he,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hu
  have ha : a * ‖v‖^2 = a^2 * ‖v‖^2 := by
    rw [← hu,← h.bisectors.1]
    ring
  have ht := mul_right_cancel₀ hp ha
  have h1 : a = 1 := by
    exact (mul_left_cancel₀ hn (show a*a = a*1 by nlinarith))
  exact h.sep (by simpa [h1] using he)

lemma Triple.unique (h : Triple L q v w) (a b : ℝ) (he : a • v + b • w = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right h.first,hb⟩
  apply (h.no_scalar (b⁻¹ * -a) _).elim
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ hb]
end
end PolarHeat
