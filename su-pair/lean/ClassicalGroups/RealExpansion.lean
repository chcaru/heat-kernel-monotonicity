/-
Transfer of the holomorphic error estimates to the kernel on the whole real interval.
-/
import ClassicalGroups.ErrorDisk

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def mainError (m : ℕ) (T z D : ℝ) := profileLog m T D/m - shape z D
def sine (D : ℝ) := -log (cardinal D)

theorem card_reg (D : ℝ) : AnalyticAt ℝ cardinal D := by
  by_cases h : D = 0
  · exact h.symm ▸ cardinal_analytic
  have hn : π*D ≠ 0 := mul_ne_zero pi_pos.ne' h
  have ha : AnalyticAt ℝ (fun x : ℝ => sin (π*x)/(π*x)) D := by fun_prop
  refine ha.congr ?_
  filter_upwards [eventually_ne_nhds h] with x hx
  exact (sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hx)).symm

theorem sine_reg (h : |D| < 1) : AnalyticAt ℝ sine D :=
  ((card_reg _).log (sinc_pos h)).neg

theorem shape_reg (z : ℝ) (h : |D| < 1) : AnalyticAt ℝ (shape z) D :=
  (sine_reg h).sub (show AnalyticAt ℝ (fun x : ℝ => z/2*x^2) D by fun_prop)

theorem nearby (h : |D| < 1/32) : ∀ᶠ x in 𝓝 D, |x| < 1/32 :=
  continuous_abs.continuousAt (gt_mem_nhds h)

theorem residue_eq (w : Domain m T z) (h : |D| < 1/32) :
    residue m T z =ᶠ[𝓝 D] restrictR (small m T z) := by
  filter_upwards [nearby h] with _ hx
  exact exact_log w hx

theorem adjust_eq (w : Scale m T z) (h : |D| < 1/32) :
    adjust z =ᶠ[𝓝 D] restrictR (correction z) := by
  filter_upwards [nearby h] with _ hx
  exact correction_eq w hx

theorem adj_reg (w : Scale m T z) (h : |D| < 1/32) :
    AnalyticAt ℝ (adjust z) D :=
  (restrict_analytic (correction_bound w) h).congr (adjust_eq w h).symm

theorem res_reg (w : Domain m T z) (h : |D| < 1/32) :
    AnalyticAt ℝ (residue m T z) D :=
  (restrict_analytic (small_bound w) h).congr (residue_eq w h).symm

theorem log_reg (w : Domain m T z) (h : |D| < 1/32) :
    AnalyticAt ℝ (profileLog m T) D := by
  have hp : AnalyticAt ℝ (fun x => (m:ℝ)*shape z x) D :=
    analyticAt_const.mul (shape_reg z (by linarith : |D| < 1))
  refine ((hp.add (adj_reg w.toScale h)).add (res_reg w h)).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply,residue]
  ring

theorem adj_bound (w : Scale m T z) (h : |D| ≤ 1/64) (k : ℕ) :
    |iteratedDeriv k (adjust z) D| ≤ k.factorial * (14:ℝ) / (1/128)^k := by
  rw [(adjust_eq w (by linarith : |D| < 1/32)).iteratedDeriv_eq k]
  exact restrict_bound (correction_bound w) h k

theorem res_bound (w : Domain m T z) (h : |D| ≤ 1/64) (k : ℕ) :
    |iteratedDeriv k (residue m T z) D| ≤ k.factorial * (big*delta m z) / (1/128)^k := by
  rw [(residue_eq w (by linarith : |D| < 1/32)).iteratedDeriv_eq k]
  exact restrict_bound (small_bound w) h k
end
end HeatKernel.FirstFoot.Layer
