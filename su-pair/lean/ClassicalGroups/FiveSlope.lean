/-
Positive logarithmic T derivative through the shorter gap.
-/
import ClassicalGroups.FivePrincipal

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak.Narrow
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}

theorem size_derivative (w : Span n T) :
    HasDerivAt (normalizedR n) (deriv (normalizedR n) T) T ∧
    -0.2 ≤ T*deriv (normalizedR n) T / normalizedR n T := by
  obtain ⟨h1,h2,h3⟩ := principal_bounds w
  have he := error_bound w
  have hh : |err n T| ≤ 1/30000 :=
    (Complex.abs_re_le_norm _).trans (he.2 _ (Metric.mem_ball_self zero_lt_one))
  obtain ⟨h4,_,h5,_⟩ := jets_on_unit he
  have eq : normalizedR n =ᶠ[𝓝 T] (fun x => principal n x + err n x) := by
    filter_upwards [lt_mem_nhds w.pos] with x hx
    exact split_eq w.npos hx
  have ha := (h1.fun_add h4).congr_of_eventuallyEq eq
  refine ⟨ha.differentiableAt.hasDerivAt,?_⟩
  rw [le_div_iff₀ (normalized_pos w.npos w.pos),ha.deriv,eq.eq_of_nhds]
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp h5).1 w.pos.le
  linarith only [hl,h2,h3,(abs_le.mp hh).1,w.top,w.upper]

theorem base (w : Span n T) :
    0.2 < ShortTime.order n - ShortTime.rho n/T - ShortTime.decay n*T := by
  have ht := w.pos
  have hπ : π^2 < 9.87 := by nlinarith [pi_lt_d4,pi_pos]
  have hr : ShortTime.rho n/T ≤ 9.87*((n:ℝ)^2-1)/60 := by
    rw [ShortTime.rho,div_le_iff₀ ht]
    have hv : 0 < (n:ℝ)^2-1 := by nlinarith [w.real]
    linarith only [mul_le_mul_of_nonneg_right w.rank hv.le,
      mul_lt_mul_of_pos_right hπ (mul_pos w.nreal hv)]
  have hc : ShortTime.decay n*T ≤ 6*((n:ℝ)-1) := by
    have hi := w.nreal
    rw [ShortTime.decay]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right w.top (by linarith [w.real] : (0:ℝ) ≤ n-1)]
  rw [ShortTime.order,dimHalf]
  have hd := w.degree
  have hu := w.cap
  rcases show n = 14 ∨ n = 15 by omega with rfl|rfl <;> norm_num at hr hc ⊢ <;> linarith

theorem slope_pos (w : Span n T) : 0 < slope n T := by
  have ht := w.pos
  apply pos_of_mul_pos_right _ ht.le
  rw [slope,mul_add,mul_sub,mul_sub,mul_div_cancel₀ _ ht.ne',← mul_div_assoc,
    show T*ShortTime.rho n/T^2 = ShortTime.rho n/T by field_simp,← mul_div_assoc]
  linarith only [base w,(size_derivative w).2]
end
end HeatKernel.FirstFoot.EarlyPeak.Narrow
