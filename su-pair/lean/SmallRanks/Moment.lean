/-
Evaluate the heat integral of each translated mode by its scalar
initial value problem, including the constant mode.
-/
import SmallRanks.Mode
import MatrixHeat.TwoPoint

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Geometric MeasureTheory

variable {n : ℕ} {f : SU n → ℝ} {t μ : ℝ}

theorem eigen_mean (hn : 0 < n) (b : Fin n) (hf : MatrixHeat.Regular f)
    (he : ∀ x, rate (canonical_frame b) f x = -μ * f x) (ht : 0 < t) :
    average hn f t = exp (-t*μ) * f 1 := by
  have hd (s) (hs : 0 < s) : HasDerivAt (average hn f) (-μ * average hn f s) s := by
    apply (average_deriv hn b hf hs).congr_deriv
    simp only [MatrixHeat.average,he,mul_left_comm (-μ),← integral_const_mul]
  let F := fun s => average hn f s * exp (s*μ)
  have hz (s) (hs : 0 < s) : HasDerivAt F 0 s := by
    refine ((hd s hs).fun_mul (((hasDerivAt_id' s).mul_const μ).exp)).congr_deriv ?_
    ring
  have hc : Continuous (fun s : ℝ => exp (s*μ)) := by fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (f 1)) := by
    have hv := (haar_source hn hf.cont).mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa only [F,MatrixHeat.average,smul_eq_mul,zero_mul,exp_zero,mul_one] using hv
  have hv : Tendsto F (𝓝[>] 0) (𝓝 (F t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := F) (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hz x hx).deriv) ht hs
  rw [← tendsto_nhds_unique hv hl,neg_mul,exp_neg]
  dsimp only [F]
  rw [mul_comm _ (exp _),← mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',one_mul]

def action (hn : 0 < n) (f : SU n → ℝ) (t : ℝ) (a : SU n) :=
  ∫ g, heat t a g * f g ∂haar hn

theorem action_eq (hn : 0 < n) (f : SU n → ℝ) (t : ℝ) (a : SU n) :
    action hn f t a = average hn (fun g => f (a*g)) t := by
  unfold action
  rw [← integral_mul_left_eq_self (μ := haar hn) (fun x => heat t a x * f x) a]
  simp only [MatrixHeat.average,heat,inv_mul_cancel_left]

theorem action_chi (hn : 0 < n) (c : ℂ) (m : Fin n → ℤ) (a : SU n) (ht : 0 < t) :
    action hn (fun g => (c * chi hn m g.val).re) t a =
      exp (-t*casimir m) * (c * chi hn m a.val).re := by
  let b : Fin n := ⟨0,hn⟩
  obtain ⟨hf,he⟩ := real_class_mode hn b c m a
  rw [action_eq,eigen_mean hn b hf he ht,mul_one]

theorem action_add (hn : 0 < n) {g : SU n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ht : 0 < t) (a : SU n) :
    action hn (fun x => f x + g x) t a = action hn f t a + action hn g t a := by
  have hc : Continuous (heat t a) := (density_cont hn ht).comp (continuous_const.mul continuous_id)
  simp only [action,mul_add]
  exact integral_add (haar_integrable hn (hc.mul hf)) (haar_integrable hn (hc.mul hg))

end
end HeatKernel.FirstFoot.SmallRanks
