/-
A spatial analyticity and strictness criterion for cosine series
on real lines. Signed coefficients are permitted.
-/
import PolarHeat.HeatSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



theorem analytic_cos_series {ι : Type*} (c w : ι → ℝ)
    (hs : Summable fun i => |c i| * exp |w i|) :
    AnalyticOnNhd ℝ (fun u => ∑' i, c i * cos (w i * u)) Set.univ := by
  let U : Set ℂ := {z : ℂ | |z.im| < 1}
  have ho : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  let F : ι → ℂ → ℂ := fun i z => c i * Complex.exp (w i * z * Complex.I)
  have hb (i : ι) (z : ℂ) (hz : z ∈ U) : ‖F i z‖ ≤ |c i| * exp |w i| := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, mul_zero, mul_one, add_zero, zero_sub]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (le_of_lt hz))
  have ha : DifferentiableOn ℂ (fun z => ∑' i, F i z) U :=
    Complex.differentiableOn_tsum_of_summable_norm hs
      (fun i => (show Differentiable ℂ (F i) by unfold F; fun_prop).differentiableOn) ho hb
  have hm (x : ℝ) : (x : ℂ) ∈ U := by simp [U]
  have he (x : ℝ) : (∑' i, F i x).re = ∑' i, c i * cos (w i * x) := by
    rw [Complex.re_tsum (Summable.of_norm_bounded hs (fun i => hb i _ (hm x)))]
    apply tsum_congr
    intro i
    simp only [F, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  intro x _
  rw [← funext he]
  exact (ha.analyticOnNhd ho _ (hm x)).re_ofReal

theorem strict_from_peak {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f Set.univ)
    (hm : AntitoneOn f (Set.Icc 0 1)) (hp : f 1 < f 0) : StrictAntiOn f (Set.Icc 0 1) := by
  intro a ha' b hb hab
  apply lt_of_le_of_ne (hm ha' hb hab.le)
  intro he
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  have h : f =ᶠ[𝓝 c] fun _ => f a := by
    filter_upwards [Ioo_mem_nhds hc hc'] with x hx
    have hI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'.1.trans hx.1.le, hx.2.le.trans hb.2⟩
    exact le_antisymm (hm ha' hI hx.1.le) (he ▸ hm hI hb hx.2.le)
  have eq := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h
  rw [eq] at hp
  exact lt_irrefl _ hp
end
end PolarHeat
