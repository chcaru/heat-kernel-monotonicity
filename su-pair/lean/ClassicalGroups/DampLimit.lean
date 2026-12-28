/-
Limits of the Gaussian and sine factors in the third and fourth derivatives.
-/
import ClassicalGroups.ScaleJet

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


theorem V_eq (m : ℕ) : V m = gamma m * ↑(m+1:ℕ) := by
  rw [V,speed,gamma];field_simp

theorem inv_V : Tendsto (fun m => (V m)⁻¹) atTop (𝓝 0) := by
  have hh := (scale_limit.inv₀ one_ne_zero).div_atTop (degrees 1)
  simpa [V_eq,div_eq_mul_inv,mul_comm] using hh

theorem m_ratio : Tendsto (fun m : ℕ => (m:ℝ)/V m) atTop (𝓝 1) := by
  have hh := (ratio_limit 0).div scale_limit one_ne_zero
  rw [div_one] at hh
  exact hh.congr' (Eventually.of_forall fun m => by simp only [Pi.div_apply,add_zero,V_eq];ring)

theorem bend_limit : Tendsto (fun m => 2*bend m (selected m)/V m^2) atTop (𝓝 1) := by
  refine m_ratio.congr' (Eventually.of_forall fun m => ?_)
  have := selected_pos m
  unfold bend V speed
  push_cast
  field_simp
  ring

theorem limit2 : Tendsto (fun m => d2 m (selected m)/V m^2) atTop (𝓝 1) := by
  have hh := bend_limit.add ((m_ratio.mul inv_V).mul_const s2)
  rw [mul_zero,zero_mul,add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun m => by simp only [d2];ring)

theorem limit4 : Tendsto (fun m => d4 m (selected m)/V m^4) atTop (𝓝 3) := by
  have hh := ((limit2.pow 2).const_mul 3).add
    ((m_ratio.mul (inv_V.pow 3)).mul_const (s4-3*s2^2))
  norm_num at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [d4]
  ring


theorem damp3 :
    Tendsto (fun m => J 3 (damp m (selected m))/V m^3) atTop (𝓝 (-4)) := by
  have hh := (tendsto_const_nhds (x := (-1:ℝ))).sub (limit2.const_mul 3)
  norm_num at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [(damp_terms _ _).2.1]
  change _ = (-(V m)^3 - 3*V m*d2 m (selected m)) / _
  have := Vpos m
  field_simp

theorem damp4 :
    Tendsto (fun m => J 4 (damp m (selected m))/V m^4) atTop (𝓝 10) := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).add (limit2.const_mul 6)).add limit4
  norm_num at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [(damp_terms _ _).2.2]
  change _ = (V m^4 + 6*V m^2*d2 m (selected m) + _) / _
  have := Vpos m
  field_simp
end
end HeatKernel.FirstFoot.EdgeJets
