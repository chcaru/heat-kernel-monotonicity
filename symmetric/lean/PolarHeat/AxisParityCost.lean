/-
Distance lower bounds for even and odd shifts and the closest signed half-period.
-/
import PolarHeat.Simultaneous

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

namespace Deck

open PDE
variable {ι : Type} {R : ι → Factor V} {Q : Submodule ℤ V} {i j : ι}
    (p : Periods R L Q) (h : Lock R L i j)

lemma axis_difference {m : ℤ} (hm : m ≠ 0) :
    ‖y‖ - ‖x‖ ≤ ‖x - m • y‖ := by
  have hh : (1:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m| from by have hp := le_abs_self m; have hn := neg_le_abs m; omega)
  have he := norm_sub_norm_le (m • y) x
  rw [norm_sub_rev,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs] at he
  rw [← Int.cast_smul_eq_zsmul ℝ]
  nlinarith [norm_nonneg y]

lemma axis_even {m : ℤ} (hm : ∃ z : ℤ, m = 2*z) (hx : ‖x‖ ≤ ‖y‖) :
    ‖x‖ ≤ ‖x - m • y‖ := by
  by_cases he : m = 0
  · simp [he]
  obtain ⟨z,hz⟩ := hm
  have hh : (2:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (show (2:ℤ) ≤ |m| from by have hp := le_abs_self m; have hn := neg_le_abs m; omega)
  have ht := norm_sub_norm_le (m • y) x
  rw [norm_sub_rev,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs] at ht
  rw [← Int.cast_smul_eq_zsmul ℝ]
  nlinarith [norm_nonneg y]

include p in
theorem endpoint_sign (hi : isolated R i) (hx : x ∈ block R i) (hl : ‖x‖ ≤ ‖axis R i‖) :
    ∃ z, (z = axis R i ∨ z = -axis R i) ∧ ‖x-z‖ = ‖axis R i‖ - ‖x‖ := by
  obtain ⟨t,ht⟩ := hi.block_mem hx
  let a := t * ‖(R i).a‖^2
  have he : x = a • axis R i := by
    rw [ht,axis,smul_smul,show a * (‖(R i).a‖^2)⁻¹ = t from
      mul_inv_cancel_right₀ (p.pos_sq i).ne' t]
  rw [he,norm_smul,Real.norm_eq_abs] at hl ⊢
  have hp : 0 < ‖axis R i‖ := by
    have he := p.length i
    have hr := inv_pos.mpr (p.pos_sq i)
    rw [← he] at hr
    nlinarith [norm_nonneg (axis R i)]
  have hb : |a| ≤ 1 := (mul_le_mul_iff_left₀ hp).mp (by rwa [one_mul])
  rcases le_total 0 a with ha|ha
  · refine ⟨_,Or.inl rfl,?_⟩
    rw [show a • axis R i - axis R i = (a-1) • axis R i by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonpos
      (sub_nonpos.mpr ((le_abs_self a).trans hb)),abs_of_nonneg ha]
    ring
  refine ⟨_,Or.inr rfl,?_⟩
  rw [sub_neg_eq_add,show a • axis R i + axis R i = (a+1) • axis R i by rw [add_smul,one_smul],norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [(abs_le.mp hb).1] : 0 ≤ a+1),abs_of_nonpos ha]
  ring

end Deck
end
end PolarHeat
