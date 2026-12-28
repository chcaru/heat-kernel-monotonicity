/-
Analyticity in time and the sign convention for the differentiated central series.
-/
import ClassicalGroups.WaveSeries
import Mathlib.Analysis.Complex.CauchyIntegral

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

def series (n : ℕ) (z : ℂ) := ∑' m : Label n, modeC m.val z

theorem time_extension (b : Fin n) (ht : 0 < t) :
    HasSum (fun m : Label n => modeC m.val t) (density t (scalar b 1) : ℂ) := by
  simp only [modeC_real]
  exact Complex.hasSum_ofReal.mpr (central_sum b 1 ht)

theorem extension_value (b : Fin n) (ht : 0 < t) :
    (series n (t:ℂ)).re = density t (scalar b 1) := by
  rw [series,(time_extension b ht).tsum_eq,Complex.ofReal_re]

theorem time_series (hn : 2 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (series n) (∑' m : Label n, -(casimir m.val:ℂ) * modeC m.val z) z := by
  have b : Fin n := ⟨0,by omega⟩
  let s := z.re / 3
  have hs : 0 < s := by positivity
  have h : s+s < z.re := by unfold s; linarith
  let H : Set ℂ := {w | s+s < w.re}
  have oh : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have ch : Convex ℝ H := convex_halfSpace_gt Complex.reCLM.isLinear (s+s)
  exact hasDerivAt_tsum_of_isPreconnected (g := fun m : Label n => modeC m.val)
    (g' := fun m w => -(casimir m.val:ℂ) * modeC m.val w)
    ((mass_sum b hs).mul_left s⁻¹) oh ch.isPreconnected (fun m w _ => modeC_deriv w _)
    (fun m w hw => by rw [modeC_norm]; exact bound_decay hn hs (le_of_lt hw) _)
    (show (z.re : ℂ) ∈ H from h) (time_extension b hz).summable h

theorem time_analytic (hn : 2 ≤ n) (b : Fin n) :
    AnalyticOnNhd ℝ (fun r => density r (scalar b 1)) (Set.Ioi 0) := by
  have hd : DifferentiableOn ℂ (series n) {z | 0 < z.re} :=
    fun _ hz => (time_series hn hz).differentiableAt.differentiableWithinAt
  intro r hr
  have ha : AnalyticAt ℝ (series n) (r:ℂ) :=
    (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) (r:ℂ) hr).restrictScalars
  apply ((Complex.reCLM.analyticAt _).comp
    (ha.comp (Complex.ofRealCLM.analyticAt r))).congr
  filter_upwards [lt_mem_nhds (show 0 < r from hr)] with y hy
  exact extension_value b hy

theorem time_derivative (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) :
    deriv (fun r => density r (scalar b 1)) t = -(∑' m : Label n, decay t m.val) := by
  have h := (time_series hn (z := (t:ℂ)) ht).real_of_complex
  have he : (∑' m : Label n, -(casimir m.val:ℂ) * modeC m.val t) =
      (-(((∑' m : Label n, decay t m.val):ℝ):ℂ)) := by
    rw [Complex.ofReal_tsum,← tsum_neg]
    exact tsum_congr fun m => by rw [modeC_real,decay,Complex.ofReal_mul,neg_mul]
  rw [he,Complex.neg_re,Complex.ofReal_re] at h
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  exact (extension_value b hr).symm
end
end HeatKernel.FirstFoot.Transitions
