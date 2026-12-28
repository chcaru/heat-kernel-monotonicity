/-
Cubic and quartic signs at the first center in sufficiently large degree.
-/
import ClassicalGroups.DampLimit

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


theorem cubic_limit : Tendsto (fun m => scaled m 3 (H m)) atTop (𝓝 (-2*exp (-1))) := by
  have hh := (profile_limit (by decide : 0 < 3)).sub (mass_limit.mul damp3)
  rw [show (3:ℕ).factorial * (-1:ℝ)^3 * exp (-1) - exp (-1) * -4 = -2*exp (-1) by
    norm_num [Nat.factorial];ring] at hh
  refine hh.congr' ?_
  filter_upwards [at_peak] with m h
  dsimp only [scaled,H,P]
  rw [prof_third h]
  unfold V Y
  ring

theorem quartic_limit : Tendsto (fun m => scaled m 4 (H m)) atTop (𝓝 (6*exp (-1))) := by
  have hh := ((profile_limit (by decide : 0 < 4)).sub (mass_limit.mul damp4)).add
    (cubic_limit.const_mul 4)
  rw [show (4:ℕ).factorial * (-1:ℝ)^4 * exp (-1) - exp (-1) * 10 + 4 * (-2*exp (-1)) =
    6*exp (-1) by norm_num [Nat.factorial];ring] at hh
  refine hh.congr' ?_
  filter_upwards [at_peak] with m h
  dsimp only [scaled,H,P]
  rw [prof_fourth h]
  have := speed_pos m h.pos
  unfold V Y
  field_simp
  ring

theorem cubic_quartic : ∀ᶠ m : ℕ in atTop,
    iteratedDeriv 3 (H m) 0 < 0 ∧ 0 < iteratedDeriv 4 (H m) 0 := by
  filter_upwards [cubic_limit.eventually (gt_mem_nhds (by
    exact mul_neg_of_neg_of_pos (by norm_num) (exp_pos _))),
    quartic_limit.eventually (lt_mem_nhds (by positivity))] with m hc hq
  have he (r : ℕ) : scaled m r (H m) = iteratedDeriv r (H m) 0 * (Y m / V m^r) := by
    rw [scaled,J,mul_div_assoc]
  have hp (r : ℕ) : 0 < Y m / V m^r := div_pos (Ypos m) (pow_pos (Vpos m) _)
  change scaled m 3 (H m) < 0 at hc
  change 0 < scaled m 4 (H m) at hq
  rw [he] at hc hq
  exact ⟨neg_of_mul_neg_left hc (hp _).le,pos_of_mul_pos_left hq (hp _).le⟩
end
end HeatKernel.FirstFoot.EdgeJets
