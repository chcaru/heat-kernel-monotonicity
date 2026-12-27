/-
A marked row of order r at least d dominates the first correction
of the common minor. Its normalized response uses a single cofactor.
-/
import FootCurvature.Minors
import FootCurvature.Pure

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial Sharp

variable {d r : ℕ} {v : ℝ}

theorem normalize {c a b : ℝ} {F : ℝ → ℝ → ℝ} (hr : 0 < r)
    (h : Lead c r F (fun _ => a) b) :
    Response c 0 (fun t x => (t⁻¹)^r * F t x) 0 b := by
  obtain ⟨P,hp,hf⟩ := h
  have hh := (tendsto_inv_atTop_zero.pow r).mul_const a
  rw [zero_pow hr.ne',zero_mul] at hh
  refine ⟨_,hh,P,hp,?_⟩
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with t ht he
  intro x
  rw [ht,factor,factor,pow_zero,one_mul,mul_add,← mul_assoc,← mul_assoc,
    ← mul_pow,inv_mul_cancel₀ he.ne',one_pow,one_mul]

def bordered (w : Orders (d+1)) (σ : ℕ) (t x : ℝ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun U := sample w (join U (core d σ t x))
  map_add' U V := by simp only [Radial.split,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' c U := by
    simp only [Radial.split,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem higher_minor (σ : ℕ) (hv : 0 < v) (hv' : v < 1) (w : Orders d)
    (hd : 0 < d) (hr : d ≤ r) :
    Lead (1-v) r (fun t x => minorAt w (common d σ) t (v*t+x))
      (fun _ => Terminal.profile w) 0 := by
  cases d with
  | zero => omega
  | succ d => exact (minor_response σ hv hv' w).higher hr

theorem adjusted_response (σ : ℕ) (hv : 0 < v) (hv' : v < 1) (w : Orders (d+1))
    (hd : 0 < d) (hr : d ≤ r) :
    Response (1-v) 0
      (fun t x => (t⁻¹)^r * bordered w σ t (v*t+x) (adjusted σ t (v*t+x) r)) 0
      (amplitude σ r * traceTerm w) := by
  have h (j : Fin (d+1)) :=
    ((pivot_response σ hv hv' r (w j)).smul ((-1:ℝ)^j.val)).mul
      (higher_minor σ hv hv' (w ∘ j.succAbove) hd hr)
      (sub_pos.mpr hv') tendsto_const_nhds tendsto_const_nhds
  have hh := normalize (hd.trans_le hr) (Lead.sum univ h)
  simp only [mul_zero,add_zero] at hh
  simp only [bordered,LinearMap.coe_mk,AddHom.coe_mk,Radial.split,core_matches,
    traceTerm,mul_sum]
  convert hh using 1
  · funext t x
    rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end HeatKernel.FirstFoot.FootCurvature
