/-
A negative real inner product detects opposite signs through the fixed complex change of basis.
-/
import FirstFoot.DualOffset

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ} {t : ℝ} {f : Heat n} {a : Sites n}

def pairing (z w : ℂ) := (z * (starRingEnd ℂ) w).re

theorem pairing_real (z : ℂ) (u v : ℝ) :
    pairing (z*u) (z*v) = Complex.normSq z * (u*v) := by
  rw [pairing,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,Complex.mul_conj,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem pairing_limit {x y : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 z)) (hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 (-z))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), pairing (x t) (y t) < 0 := by
  have he : pairing z (-z) < 0 := by
    rw [pairing,map_neg,mul_neg,Complex.mul_conj,Complex.neg_re,Complex.ofReal_re]
    exact neg_neg_of_pos (Complex.normSq_pos.mpr hz)
  have hh : Tendsto (fun t => pairing (x t) (y t)) (𝓝[>] (0:ℝ)) (𝓝 (pairing z (-z))) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hx.mul
      (Complex.continuous_conj.continuousAt.tendsto.comp hy))
  exact hh.eventually (gt_mem_nhds he)

def normFactor (n : ℕ) (t v : ℝ) :=
  (∏ i : Fin n, (bell n t i.val)⁻¹) * scale n t v

theorem normFactor_pos (n : ℕ) (ht : 0 < t) (v : ℝ) : 0 < normFactor n t v :=
  mul_pos (prod_pos fun _ _ => inv_pos.mpr (exp_pos _)) (scale_pos _ ht _)

theorem normalized_det (hf : Fits f a) (ht : 0 < t) (v : ℝ) :
    (normalized a t v).det = (mix n).det * (↑(normFactor n t v * f.eval t (2*t*v)):ℂ) := by
  rw [normalized,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,determinant hf ht,normFactor]
  simp only [Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_inv]
  ring

theorem opposite (hf : Fits f a) (ht : 0 < t) (v w : ℝ)
    (h : pairing (normalized a t v).det (normalized a t w).det < 0) :
    f.eval t (2*t*v)*f.eval t (2*t*w) < 0 := by
  rw [normalized_det hf ht,normalized_det hf ht,pairing_real,
    mul_mul_mul_comm (normFactor n t v)] at h
  exact neg_of_mul_neg_right (neg_of_mul_neg_right h (Complex.normSq_nonneg _))
    (mul_pos (normFactor_pos _ ht _) (normFactor_pos _ ht _)).le

end DualHeat

end
end HeatKernel.FirstFoot
