/-
The analytic generating function for the diagonal, proved by its differential equation.
-/
import ClassicalGroups.ReversedRow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def affine (s : ℂ) := 1+s
def gen (T : ℝ) (s : ℂ) := Complex.exp (2*T*s/(1+s))/(1+s)

theorem af_reg : AnalyticAt ℂ affine 0 := analyticAt_const.add analyticAt_id

theorem gen_reg (T : ℝ) : AnalyticAt ℂ (gen T) 0 := by
  have ha : affine 0 ≠ 0 := by simp [affine]
  exact (((analyticAt_const.mul analyticAt_id).div af_reg ha).cexp).div af_reg ha

theorem gen_de (T : ℝ) :
    affine * deriv (affine * gen T) =ᶠ[𝓝 0] fun s : ℂ => 2*T*gen T s := by
  have he : affine * gen T =ᶠ[𝓝 0] fun s : ℂ => Complex.exp (2*T*s/(1+s)) := by
    filter_upwards [af_reg.continuousAt.eventually_ne (show affine 0 ≠ 0 by simp [affine])] with s h
    simp [gen,affine] at h ⊢
    field_simp
  filter_upwards [he.deriv,af_reg.continuousAt.eventually_ne (show affine 0 ≠ 0 by simp [affine])] with s e h
  have hd := ((((hasDerivAt_id' s).const_mul (2*(T:ℂ))).div
    ((hasDerivAt_id' s).const_add (1:ℂ)) h).cexp).deriv
  simp only [Pi.div_apply] at hd
  rw [Pi.mul_apply,e,hd,gen]
  unfold affine at *
  field_simp
  ring

theorem affine_rule {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    iteratedDeriv (j+1) (affine*f) 0 =
    iteratedDeriv (j+1) f 0 + ↑(j+1:ℕ) * iteratedDeriv j f 0 := by
  rw [iteratedDeriv_mul af_reg.contDiffAt hf.contDiffAt,sum_range_succ',sum_range_succ']
  have hh (k : ℕ) : iteratedDeriv (k+1) affine 0 = if k = 0 then 1 else 0 := by
    rw [show affine = fun x : ℂ => 1+id x from rfl,iteratedDeriv_const_add (by omega),iteratedDeriv_id]
    simp
  simp [hh,affine]
  exact add_comm _ _

theorem gen_first (T : ℝ) : iteratedDeriv 1 (gen T) 0 = 2*T-1 := by
  have he := (gen_de T).eq_of_nhds
  have h := affine_rule (gen_reg T) 0
  simp only [Pi.mul_apply,show affine 0 = 1 by simp [affine],one_mul] at he
  simp [iteratedDeriv_one,he,show gen T 0 = 1 by simp [gen]] at h
  simpa only [iteratedDeriv_one] using eq_sub_of_add_eq h.symm

theorem gen_step (T : ℝ) (j : ℕ) :
    iteratedDeriv (j+2) (gen T) 0 =
      (2*(T:ℂ) - 2*↑(j+1:ℕ)-1)*iteratedDeriv (j+1) (gen T) 0 -
        (↑(j+1:ℕ):ℂ)^2*iteratedDeriv j (gen T) 0 := by
  have h := (gen_de T).iteratedDeriv_eq (j+1)
  rw [affine_rule (af_reg.mul (gen_reg T)).deriv,← iteratedDeriv_succ',
    ← iteratedDeriv_succ',affine_rule (gen_reg T),affine_rule (gen_reg T),
    iteratedDeriv_const_mul _ (gen_reg T).contDiffAt] at h
  push_cast at *
  linear_combination h
end
end HeatKernel.FirstFoot.Layer
