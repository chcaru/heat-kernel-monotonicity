/-
Strict positivity from the convolution square. A zero would force
a translate of the half-time solution to vanish on an open set.
Analytic continuation along an exponential path returns to a point
where the half-time solution is nonzero.
-/
import MatrixHeat.Uniqueness

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem analytic_path (hn : 0 < n) (ht : 0 < t) (g : SU n) (X : Mat n)
    (hx : PathInGroup X) :
    AnalyticOnNhd ℝ (fun r => (density t (g * ray X hx r):ℂ)) Set.univ := by
  let f := fun z : ℂ => field hn t (g.val * NormedSpace.exp (z • X))
  have hd : Differentiable ℂ f := ((field_smooth hn ht).differentiable (by simp)).comp
    ((differentiable_const _).mul (fun z => (hasDerivAt_exp_smul_const X z).differentiableAt))
  have he : f ∘ Complex.ofRealCLM = (fun r => (density t (g * ray X hx r):ℂ)) := by
    funext r
    change field hn t (g.val * NormedSpace.exp ((r:ℂ) • X)) = _
    rw [Complex.coe_smul]
    exact field_value hn ht (g * ray X hx r)
  rw [← he]
  exact fun r _ => ((hd.analyticAt (Complex.ofRealCLM r)).restrictScalars
    (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt r)

theorem nonzero_somewhere (hn : 0 < n) (ht : 0 < t) : ∃ g : SU n, density t g ≠ 0 := by
  by_contra! h
  have hs := haar_mass hn ht
  simp [h] at hs

theorem product_zero (hn : 0 < n) (ht : 0 < t) (g : SU n) (hz : density (t+t) g = 0)
    (x : SU n) : density t x * density t (g*x) = 0 := by
  let F := fun y => density t y * density t (g*y)
  have hc : Continuous F := (density_cont hn ht).mul
    ((density_cont hn ht).comp (continuous_const.mul continuous_id))
  have hf : 0 ≤ F := fun _ => mul_nonneg (density_nonneg hn ht _) (density_nonneg hn ht _)
  have he := (integral_eq_zero_iff_of_nonneg hf (haar_integrable hn hc)).mp
    ((product hn ht ht g).trans hz)
  exact congrFun ((hc.ae_eq_iff_eq (haar hn) continuous_zero).mp he) x

theorem density_pos (hn : 0 < n) (ht : 0 < t) (g : SU n) : 0 < density t g := by
  refine lt_of_le_of_ne (density_nonneg hn ht g) ?_
  intro hz
  let s := t/2
  have hs : 0 < s := half_pos ht
  have hm : density (s+s) g = 0 := by rw [show s+s = t from add_halves t,hz]
  obtain ⟨x,hx⟩ := nonzero_somewhere hn hs
  obtain ⟨X,hX,he⟩ := log_exists ((g*x)⁻¹ * x)
  let R := ray X hX.path
  have hr : Continuous R := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun r => (velocity X hX.path r).continuousAt) _
  have h0 : R 0 = 1 := Subtype.ext (by change NormedSpace.exp ((0:ℝ) • X) = 1; simp)
  have h1 : R 1 = (g*x)⁻¹ * x := Subtype.ext (by
    change NormedSpace.exp ((1:ℝ) • X) = _
    rw [one_smul,he])
  have hc : Continuous (fun r => density s (x * R r)) :=
    (density_cont hn hs).comp (continuous_const.mul hr)
  have hnz : density s (x * R 0) ≠ 0 := by rw [h0,mul_one]; exact hx
  have hl : (fun r => (density s (g*x*R r):ℂ)) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [hc.continuousAt.eventually (eventually_ne_nhds hnz)] with r h
    rw [mul_assoc,Complex.ofReal_eq_zero]
    exact (mul_eq_zero.mp (product_zero hn hs g hm (x*R r))).resolve_left h
  have ha := analytic_path hn hs (g*x) X hX.path
  have hh : (density s (g*x*R 1):ℂ) = 0 :=
    congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hl) 1
  rw [h1,mul_inv_cancel_left,Complex.ofReal_eq_zero] at hh
  exact hx hh

end
end HeatKernel.FirstFoot.MatrixHeat
