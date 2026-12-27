/-
The ordinary forward quotient of one phase is bounded by its
absolute frequency. The estimate holds globally for real increments.
-/
import FirstFoot.WeylPlain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Complex (I)

def quotient (k : ℤ) (e : ℝ) : ℂ := (oscillation k e - 1)/(e:ℂ)

theorem quotient_mul (k : ℤ) (e : ℝ) :
    (e:ℂ) * quotient k e = oscillation k e - 1 := by
  by_cases he : e = 0
  · simp [he,osc_zero]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)

theorem quotient_limit (k : ℤ) :
    Tendsto (quotient k) (𝓝[≠] 0) (𝓝 (freq k)) := by
  have he := (osc_deriv k 0).tendsto_slope
  rw [osc_zero,mul_one] at he
  refine he.congr' (Eventually.of_forall fun e => ?_)
  rw [slope_def_module,osc_zero,sub_zero,Complex.real_smul,Complex.ofReal_inv,quotient]
  ring

theorem quotient_bound (k : ℤ) (e : ℝ) : ‖quotient k e‖ ≤ ‖freq k‖ := by
  by_cases he : e = 0
  · simp [he,quotient]
  have hp : 0 < ‖(e:ℂ)‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr he)
  apply le_of_mul_le_mul_left _ hp
  rw [← norm_mul,quotient_mul,mul_comm,← norm_mul]
  have hz : freq k * (e:ℂ) = I * ((2*π*k*e:ℝ):ℂ) := by
    unfold freq
    push_cast
    ring
  rw [oscillation,hz,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def separated (e : ℝ) (u : Vec n) (m : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => quotient (m i) e ^ orders u j * oscillation (m i) (u j)

theorem separated_limit (u : Vec n) (m : Fin n → ℤ) :
    Tendsto (fun e => (separated e u m).det) (𝓝[≠] 0) (𝓝 (jets u m).det) := by
  have hc : Continuous (fun x : Matrix (Fin n) (Fin n) ℂ => x.det) := continuous_id.matrix_det
  have ha : Tendsto (fun e => separated e u m) (𝓝[≠] 0) (𝓝 (jets u m)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ((quotient_limit (m i)).pow (orders u j)).mul_const _
  exact (hc.tendsto _).comp ha

end
end HeatKernel.FirstFoot.Weyl
