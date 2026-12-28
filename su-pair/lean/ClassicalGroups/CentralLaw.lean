/-
The exact SU(n) central coefficients, including positivity, log concavity and normalization by the zeroth coefficient.
-/
import ClassicalGroups.CentralShift
import FirstFoot.WeylPoisson
import FirstFoot.LatInverse
import MatrixHeat.Strict

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Weyl

def coefficient (b : Fin n) (t : ℝ) (j : ℤ) :=
  exp (-(π^2/t)*(j:ℝ)^2/n) * density t (scalar b j) / density t (1:Turns.SU n)

theorem scalar_zero (b : Fin n) : scalar b 0 = 1 := by
  apply Subtype.ext
  rw [scalar_eq]
  simp [Transitions.root,Turns.phase]

theorem wrap_scalar (b : Fin n) (j : ℤ) (ht : 0 < t) :
    density t (scalar b j) = wrap (π^2/t) (Transitions.lift b (-j)) / Turns.scale n (π^2/t) := by
  rw [negative_move,inversion]
  exact Complex.ofReal_injective ((density_lift b j ht).symm.trans
    (heat_eq (Fin.pos b) ht (lift_sum b j)))

namespace Row

variable (R : Row n T)

theorem identity (b : Fin n) (j : ℤ) :
    wrap T (Transitions.lift b (-j)) =
      exp (T*(j:ℝ)^2/n) * R.scale / Lattice.constant n * R.law.mass j := by
  have h : Gaussian.wave (n+1) j * Weyl.levels T 0 j = R.scale * R.law.mass j :=
    congrFun R.levels j
  have hw := Gaussian.wave_sq (n+1) j
  have he : Gaussian.wave (n+1) j ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hc := Lattice.constant_pos n
  change Weyl.levels T (Transitions.lift b (-j)) 0 / normal _ = _
  rw [shifted_level b j R.ht,shifted_normal]
  field_simp
  linear_combination ((Gaussian.wave (n+1) j) * h - (Weyl.levels T 0 j) * hw)

theorem coefficient_identity (b : Fin n) (ht : 0 < t) (e : π^2/t = T) (j : ℤ) :
    coefficient b t j = R.law.mass j / R.law.mass 0 := by
  have hs := Turns.scale_pos R.hn R.ht
  have hc := Lattice.constant_pos n
  have hz := R.scale_ne
  have hm := R.mass_zero
  rw [coefficient,← scalar_zero b,wrap_scalar b j ht,wrap_scalar b 0 ht,e,
    R.identity,R.identity,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_div,exp_zero,one_mul,neg_mul,neg_div,exp_neg]
  field_simp

theorem coefficient_pos (b : Fin n) (ht : 0 < t) (j : ℤ) : 0 < coefficient b t j :=
  div_pos (mul_pos (exp_pos _) (MatrixHeat.density_pos (Fin.pos b) ht _))
    (MatrixHeat.density_pos (Fin.pos b) ht _)

theorem ratio_bound {j : ℤ} (hj : 0 ≤ j) :
    R.law.mass (j+1) / R.law.mass 0 ≤
    R.law.mass j / R.law.mass 0 * (R.law.mass 1 / R.law.mass 0) := by
  rcases hj.eq_or_lt with h|h
  · rw [← h,zero_add,div_self R.mass_zero.ne',one_mul]
  have hh := R.pf 0 j h j (j+1) (by omega)
  simp at hh
  have hp := R.mass_zero
  field_simp
  linarith

end Row


theorem coefficient_power (b : Fin n) (ht : 0 < t) (k : ℕ) :
    coefficient b t k ≤ coefficient b t 1 ^ k := by
  obtain ⟨R⟩ := exists_row (Fin.pos b) (show 0 < π^2/t by positivity)
  induction k with
  | zero => simp [R.coefficient_identity b ht rfl,R.mass_zero.ne']
  | succ k ih =>
    rw [pow_succ,Int.natCast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (Row.coefficient_pos b ht 1).le)
    simp only [R.coefficient_identity b ht rfl]
    exact R.ratio_bound (by positivity)

theorem coefficient_le (b : Fin n) (ht : 0 < t) (j : ℤ) :
    coefficient b t j ≤ exp (-(π^2/t)*(j:ℝ)^2/n) := by
  have h : density t (scalar b j) ≤ density t (scalar b 0) := by
    apply hasSum_le _ (central_sum b j ht) (central_sum b 0 ht)
    intro m
    have hc : cosine j m.val ≤ cosine 0 m.val := by
      simpa [cosine,Transitions.root,Turns.phase] using
        (le_abs_self _).trans (cos_abs j m.val)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (by positivity)) (by positivity)
  rw [scalar_zero] at h
  rw [coefficient,div_le_iff₀ (MatrixHeat.density_pos (Fin.pos b) ht _)]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le
end
end HeatKernel.FirstFoot.Winding
