/-
The parity factor from changing rays is scalar after the shift, so normalization removes it.
-/
import FirstFoot.SlideSeries
import FirstFoot.GaussProduct

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {t y : ℝ} {n m : ℕ} {X : Jets.Path n}

theorem opposite_slide (f : Coeff) (p : ℤ) :
    slide p (-twist f) = (-((-1:ℝ)^p.natAbs)) • twist (slide p f) := by
  funext i
  simp only [slide,Pi.neg_apply,twist,Pi.smul_apply,smul_eq_mul,sign_add]
  ring

theorem normalize_twist {a : ℝ} (ha : a ≠ 0) (f : Coeff) :
    ((a • twist f) 0)⁻¹ • (a • twist f) = (f 0)⁻¹ • twist f := by
  rw [smul_smul,Pi.smul_apply,smul_eq_mul,show twist f 0 = f 0 by simp [twist],
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ ha,mul_one]

theorem Product.moved (h : Product X m 1 m y) (ht : 0 < t) (c : ℝ) (p : ℕ) :
    ((coefficients m 1 (m+1) ht c).move p).f y 0 ≠ 0 ∧
    ((coefficients m 1 (m+1) ht c).move p).normal y 0 =
      Laurent.base (((X.row t ht).slide p).bits ht c) := by
  obtain ⟨u,hu,he⟩ := h.tilt ht c
  let a := -((-1:ℝ)^(p:ℤ).natAbs)*u
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hu.ne'
  let V := ((X.row t ht).slide p).bits ht c
  have hv : 0 < V.mass 0 := ((X.row t ht).slide p).bits_zero ht c
  have hw : ((coefficients m 1 (m+1) ht c).move p).f y = a • twist V.mass := by
    change slide p ((coefficients m 1 (m+1) ht c).f y) = _
    rw [coefficient_flip,opposite_slide,he]
    change _ • twist (u • slide p ((X.tail ht).law c).mass) = _
    rw [twist_scalar,smul_smul]
    dsimp only [V]
    rw [slide_bits (X.row t ht) ht p c]
    rfl
  rw [Series.normal,add_zero,hw,normalize_twist ha]
  exact ⟨mul_ne_zero ha (by simpa [twist] using hv.ne'),rfl⟩

end Gaussian

end
end HeatKernel.FirstFoot
