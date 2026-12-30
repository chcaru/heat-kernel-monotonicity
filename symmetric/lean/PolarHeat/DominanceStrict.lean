/-
Dominance of the half sum and strict energy increase in the integral order.
-/
import PolarHeat.PositiveHalfSum

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

lemma height_dominant (_f : Oriented R q) : Dominant R q q := by
  intro a ha
  rw [real_inner_comm]
  exact ha.2.le

theorem rho_dominant (f : Oriented R q) : Dominant R q (rho R q) := by
  intro a ha
  have hc : linearCost R (reflect a q) = linearCost R q := by
    obtain ⟨i,rfl|rfl⟩ := ha.1
    · exact linear_invariant f.inv i q
    rw [ClassicalType.Band.neg_reflect]
    exact linear_invariant f.inv i q
  have hl := rho_le R q (reflect a q)
  rw [hc,← rho_eq f (height_dominant f),reflect_eq,inner_sub_right,
    real_inner_smul_right] at hl
  have hp : 0 < height a q := by
    rw [height_eq,real_inner_comm]
    exact div_pos (mul_pos two_pos ha.2) (sq_pos_of_pos (norm_pos_iff.mpr (f.ne ha.1)))
  exact nonneg_of_mul_nonneg_right (by linarith) hp

theorem Dominant.strict_energy (h : Dominant R q u) (f : Oriented R q)
    (h' : Dominant R q v) (hl : u-v ∈ cone R q) (hne : u ≠ v) :
    energy R v < energy R u := by
  have hn : ‖v‖ < ‖u‖ := lt_of_not_ge (fun hle => hne (h'.equal hl hle))
  have hm := (rho_dominant f).nonneg hl
  rw [inner_sub_right] at hm
  rw [h.energy_eq f,h'.energy_eq f]
  exact add_lt_add_of_lt_of_le (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hn)
    (sub_nonneg.mp hm)

end
end PolarHeat.Harmonic
