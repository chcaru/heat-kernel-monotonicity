/-
Logarithmic derivative estimates with absolute constants.
-/
import ClassicalGroups.PlateauDeriv

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def correction (n : ℕ) (T : ℝ) := T*deriv (normalizedR n) T / normalizedR n T

def errorCap := 136*roof/floorVal

theorem floor_pos : 0 < floorVal := by unfold floorVal;positivity

theorem roof_pos : 0 < roof := by unfold roof;positivity

theorem cap_pos : 0 < errorCap := div_pos (mul_pos (by norm_num) roof_pos) floor_pos

theorem correction_bound (p : Plateau n T) : |correction n T| ≤ errorCap := by
  have h := normalized_lower p
  have ht := p.pos
  have ha := (jets_estimate p).2.2.1
  rw [correction,abs_div,abs_mul,abs_of_pos ht,abs_of_pos (floor_pos.trans_le h)]
  refine div_le_div₀ (mul_pos (by norm_num) roof_pos).le ?_ floor_pos h
  linarith [(le_div_iff₀ ht).mp ha,roof_pos]

theorem correction_slope (p : Plateau n T) :
    ∃ c, HasDerivAt (correction n) c T ∧ T*c ≤ errorCap := by
  obtain ⟨h,h',h1,h2⟩ := jets_estimate p
  have ht := p.pos
  have hf := normalized_lower p
  have hp := floor_pos.trans_le hf
  refine ⟨_,(((hasDerivAt_id' T).fun_mul h').div h hp.ne'),?_⟩
  let a := deriv (normalizedR n) T
  let b := deriv (deriv (normalizedR n)) T
  let f := normalizedR n T
  have ha : T*a + T^2*b ≤ 136*roof := by
    have h3 := (le_div_iff₀ ht).mp ((le_abs_self a).trans h1)
    have h4 := (le_div_iff₀ (sq_pos_of_pos ht)).mp ((le_abs_self b).trans h2)
    linarith
  have he : (T*a + T^2*b)/f ≤ errorCap :=
    div_le_div₀ (mul_pos (by norm_num) roof_pos).le ha floor_pos hf
  refine le_trans ?_ he
  change T*(((1*a + T*b)*f - T*a*a)/f^2) ≤ _
  have : 0 < f := hp
  field_simp
  nlinarith [sq_nonneg (T*a)]
end
end HeatKernel.FirstFoot.ShortTime
