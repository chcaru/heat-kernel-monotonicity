/-
An equality case of the triangle inequality on a single column.
If the endpoint phase is strictly between minus pi and pi, the
midpoint is forced, including when the phase vanishes.
-/
import CommonRay.Intrinsic

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {z : ℂ} {α β θ : ℝ}

def angle (z : ℂ) := arccos z.re

theorem cos_angle (hz : Complex.normSq z ≤ 1) : cos (angle z) = z.re := by
  rw [Complex.normSq_apply] at hz
  exact cos_arccos (by nlinarith [sq_nonneg z.im]) (by nlinarith [sq_nonneg z.im])

theorem im_angle (hz : Complex.normSq z ≤ 1) : |z.im| ≤ sin (angle z) := by
  apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))
  rw [sq_abs]
  have he := sin_sq_add_cos_sq (angle z)
  rw [cos_angle hz] at he
  unfold angle at he
  rw [Complex.normSq_apply] at hz
  nlinarith

theorem triangle_angle (hz : Complex.normSq z ≤ 1) (hθ : |θ| < π) :
    |θ| ≤ angle z + angle (conj z * Turns.turn θ) := by
  have ha : 0 ≤ angle z := arccos_nonneg _
  have hb : 0 ≤ angle (conj z * Turns.turn θ) := arccos_nonneg _
  rcases le_total |θ| (angle z) with h|h
  · exact h.trans (le_add_of_nonneg_right hb)
  have hi : z.im * sin θ ≤ sin (angle z) * sin |θ| := by
    have hs : |sin θ| = sin |θ| := by
      have hs := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) hθ.le
      rcases le_total 0 θ with hp|hp
      · rw [abs_of_nonneg hp] at hs ⊢
        exact abs_of_nonneg hs
      rw [abs_of_nonpos hp,sin_neg] at hs ⊢
      exact abs_of_nonpos (neg_nonneg.mp hs)
    rw [← hs]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (im_angle hz) (abs_nonneg _)))
  have he : (conj z * Turns.turn θ).re ≤ cos (|θ| - angle z) := by
    rw [cos_sub,cos_abs,cos_angle hz,Turns.turn,Complex.mul_re,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.conj_re,Complex.conj_im]
    linarith
  have hh := Real.arccos_le_arccos he
  rw [arccos_cos (sub_nonneg.mpr h) (by linarith)] at hh
  exact sub_le_iff_le_add'.mp hh

theorem angle_energy (hz : Complex.normSq z ≤ 1) (hθ : |θ| < π) :
    θ^2 ≤ 2*(angle z ^ 2 + angle (conj z * Turns.turn θ) ^ 2) := by
  have he := pow_le_pow_left₀ (abs_nonneg θ) (triangle_angle hz hθ) 2
  rw [sq_abs] at he
  nlinarith [sq_nonneg (angle z - angle (conj z * Turns.turn θ))]

theorem equal_phase (hz : Complex.normSq z ≤ 1) (hθ : |θ| < π)
    (he : θ^2 = 2*(angle z ^ 2 + angle (conj z * Turns.turn θ) ^ 2)) :
    z = Turns.turn (θ/2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg θ) (triangle_angle hz hθ) 2
  rw [sq_abs] at h1
  have h2 : angle z = angle (conj z * Turns.turn θ) := by nlinarith
  rw [← h2] at he
  have ha : |θ|/2 = angle z := by
    have h3 : 0 ≤ angle z := arccos_nonneg _
    nlinarith [sq_abs θ,abs_nonneg θ]
  have hc : cos (θ/2) = cos (angle z) := by
    rw [← ha,show |θ|/2 = |θ/2| by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)],cos_abs]
  have hp : 0 < cos (θ/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hθ).1],by linarith [(abs_lt.mp hθ).2]⟩
  have hz' : Complex.normSq (conj z * Turns.turn θ) ≤ 1 := by
    rwa [map_mul,turn_norm,mul_one,Complex.normSq_conj]
  have hv := cos_angle hz'
  rw [← h2,← hc,Turns.turn,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] at hv
  have hre := (cos_angle hz).symm.trans hc.symm
  have hid : cos θ = 2*cos (θ/2)^2-1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (θ/2)
  have hid' : sin θ = 2*sin (θ/2)*cos (θ/2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using sin_two_mul (θ/2)
  rw [hre,hid,hid'] at hv
  have hd : z.im * sin (θ/2) = sin (θ/2)^2 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination -1/2 * hv - cos (θ/2) * sin_sq_add_cos_sq (θ/2)
  rw [Complex.normSq_apply,hre] at hz
  have him : z.im = sin (θ/2) := by nlinarith [sin_sq_add_cos_sq (θ/2)]
  apply Complex.ext
  · simpa only [Turns.turn,Complex.exp_ofReal_mul_I_re] using hre
  simpa only [Turns.turn,Complex.exp_ofReal_mul_I_im] using him

end
end HeatKernel.FirstFoot.SmallRanks
