/-
Discrete spectral data, including arbitrary finite ties. All
nonnegative rates are allowed. Absolute convergence at each positive
time suffices for analyticity, regrouping and the leading-term test.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



/-- Real exponential series, before summation over a multiple eigenvalue. -/
structure HeatSeries (ι : Type*) where
  rate : ι → ℝ
  coeff : ι → ℝ
  nonneg : ∀ i, 0 ≤ rate i
  finite : ∀ R, {i | rate i ≤ R}.Finite
  summable : ∀ t : ℝ, 0 < t → Summable fun i => coeff i * exp (-rate i * t)

namespace HeatSeries

variable {ι : Type*} (D : HeatSeries ι)

def value (t : ℝ) := ∑' i, D.coeff i * exp (-D.rate i * t)

def mass (c : ℝ) : ℝ := ∑' i : D.rate ⁻¹' {c}, D.coeff i

lemma grouped {t : ℝ} (ht : 0 < t) :
    HasSum (fun c => D.mass c * exp (-c * t)) (D.value t) := by
  refine ((D.summable t ht).hasSum.tsum_fiberwise D.rate).congr_fun fun c => ?_
  rw [mass, ← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [show D.rate (i : ι) = c from i.2]

lemma mass_zero (c : ℝ) (h : ∀ i, D.rate i ≠ c) : D.mass c = 0 := by
  haveI : IsEmpty (D.rate ⁻¹' ({c} : Set ℝ)) := ⟨fun i => h i i.2⟩
  simp [mass]

lemma first {c : ℝ} (hc : D.mass c ≠ 0) :
    ∃ a, D.mass a ≠ 0 ∧ ∀ b, b < a → D.mass b = 0 := by
  have hf : {x | x ≤ c ∧ D.mass x ≠ 0}.Finite := by
    refine ((D.finite c).image D.rate).subset fun x hx => ?_
    by_contra h
    exact hx.2 (D.mass_zero x fun i hi => h ⟨i, hi.le.trans hx.1, hi⟩)
  obtain ⟨a, ha, hm⟩ := hf.toFinset.exists_min_image id
    ⟨c, hf.mem_toFinset.mpr ⟨le_rfl, hc⟩⟩
  obtain ⟨ha, he⟩ := hf.mem_toFinset.mp ha
  refine ⟨a, he, fun b hb => ?_⟩
  by_contra hn
  exact hb.not_ge (hm _ (hf.mem_toFinset.mpr ⟨hb.le.trans ha, hn⟩))

theorem analytic : AnalyticOnNhd ℝ D.value (Set.Ioi 0) := by
  intro t ht
  change 0 < t at ht
  let U : Set ℂ := {z : ℂ | t / 2 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ι → ℂ → ℂ := fun i z => D.coeff i * Complex.exp (-(D.rate i : ℂ) * z)
  have ha : DifferentiableOn ℂ (fun z => ∑' i, F i z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (D.summable _ (half_pos ht)).norm
      (fun i => (show Differentiable ℂ (F i) by unfold F; fun_prop).differentiableOn) ho ?_
    intro i z hz
    simp only [F, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul,
      sub_zero, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hz) (neg_nonpos.mpr (D.nonneg i))))
      (norm_nonneg _)
  have hp : (t : ℂ) ∈ U := half_lt_self ht
  have h := (ha.analyticOnNhd ho _ hp).re_ofReal
  have he : D.value = fun x : ℝ => (∑' i, F i x).re := by
    funext x
    have hh : (D.value x : ℂ) = ∑' i, F i x := by
      simp [value, Complex.ofReal_tsum, F, Complex.ofReal_exp]
    exact congrArg Complex.re hh
  exact he.symm ▸ h

end HeatSeries
end
end PolarHeat
