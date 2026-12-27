/-
The action on constants and on every positive Laplace eigenmode.
The scalar initial value problem is solved directly by an integrating
factor, with the mean removed before Mellin integration.
-/
import CommonRay.Green

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β t : ℝ} {f : SU n → ℝ}

variable {μ : ℝ}

theorem eigen_zero_mean (hn : 0 < n) (h : Axes B) (hf : h.Regular f)
    (hp : 0 < μ) (he : ∀ x, h.beltrami f x = -μ * f x) :
    (∫ x, f x ∂haar hn) = 0 := by
  have hh := beltrami_zero_mean hn h hf
  simp only [he,integral_const_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hp.ne')

theorem pairing_eigen (hn : 0 < n) (h : Axes B) (a : SU n) (hf : h.Regular f)
    (hp : 0 < μ) (he : ∀ x, h.beltrami f x = -μ * f x) (ht : 0 < t) :
    pairing hn a f t = exp (-μ*t) * f a := by
  have hd (s) (hs : 0 < s) : HasDerivAt (pairing hn a f) (-μ * pairing hn a f s) s := by
    apply (pairing_deriv hn h a hf hs).congr_deriv
    simp only [pairing,he,mul_left_comm (-μ),← integral_const_mul]
  let F := fun s => pairing hn a f s * exp (μ*s)
  have hz (s) (hs : 0 < s) : HasDerivAt F 0 s := by
    refine ((hd s hs).fun_mul (((hasDerivAt_id' s).const_mul μ).exp)).congr_deriv ?_
    ring
  have hr : MatrixHeat.Regular f := (h.regular_iff hn _).mp hf
  have hc : Continuous (fun s : ℝ => exp (μ*s)) := by fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (f a)) := by
    have hv := (pairing_source hn a hr.cont).mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa only [eigen_zero_mean hn h hf hp he,sub_zero,mul_zero,exp_zero,mul_one] using hv
  have hv : Tendsto F (𝓝[>] 0) (𝓝 (F t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := F) (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hz x hx).deriv) ht hs
  rw [← tendsto_nhds_unique hv hl,neg_mul,exp_neg]
  dsimp only [F]
  rw [mul_comm _ (exp _),← mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',one_mul]

theorem multiplier (hn : 2 ≤ n) (h : Axes B) (a : SU n) (hf : h.Regular f)
    (hp : 0 < μ) (he : ∀ x, h.beltrami f x = -μ * f x) (hb : 0 < β) :
    let hu : 0 < n := by omega
    (∫ x, potential β (a⁻¹*x) * f x ∂haar hu) = μ ^ (-β) * f a := by
  have hu : 0 < n := by omega
  have hr : MatrixHeat.Regular f := (h.regular_iff hu _).mp hf
  have hi : (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * pairing hu a f t) =
      (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * exp (-μ*t)) * f a := by
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [pairing_eigen hu h a hf hp he ht,mul_assoc]
  have hg := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (show -1 < β-1 by linarith) hp
  simp only [rpow_one,sub_add_cancel,div_one,mul_one] at hg
  refine (paired_potential hn a hr.cont hb).2.2.trans ?_
  rw [hi,hg,mul_right_comm,mul_div_cancel_right₀ _ (Gamma_pos_of_pos hb).ne']

end
end HeatKernel.FirstFoot.CommonRay
