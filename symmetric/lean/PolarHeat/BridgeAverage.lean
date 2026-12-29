/-
A signed integral divided by a positive heat weight. This does
not assume a limiting probability distribution on the midpoint set.
-/
import PolarHeat.UniformNear
import Mathlib.Tactic.FieldSimp

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {W J : ι → X → ℝ} {a : ℝ}

omit [MetricSpace X] in
lemma integral_error {W J : X → ℝ} (hw : Integrable W μ) (hj : Integrable J μ)
    {ε : ℝ} (he : ∀ x, |J x - a * W x| ≤ ε * (W x + 1)) :
    |(∫ x, J x ∂μ) - a * (∫ x, W x ∂μ)| ≤ ε * ((∫ x, W x ∂μ) + 1) := by
  have hg := hw.const_mul a
  rw [← integral_const_mul, ← integral_sub hj hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
  have hb := integral_mono ((hj.sub hg).norm) ((hw.add h1).const_mul ε)
    (show _ ≤ _ from fun x => by simpa using he x)
  simpa only [Pi.sub_apply, Pi.add_apply, integral_const_mul, integral_add hw h1, integral_const,
    probReal_univ, one_smul] using hb

lemma average [CompactSpace X] (hp : ∀ᶠ t in l, ∀ x, 0 < W t x)
    (hw : ∀ᶠ t in l, Integrable (W t) μ) (hj : ∀ᶠ t in l, Integrable (J t) μ)
    (h : ∀ x, LocalControl l W J a x)
    {c : ℝ} (hc : 0 < c) (hm : ∀ᶠ t in l, c ≤ ∫ x, W t x ∂μ) :
    Tendsto (fun t => (∫ x, J t x ∂μ) / ∫ x, W t x ∂μ) l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let ε := δ*c / (2*(c+1))
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [uniform_error h hp hε, hw, hj, hm] with t he hwt hjt hmt
  let A := ∫ x, W t x ∂μ
  let B := ∫ x, J t x ∂μ
  have ha : 0 < A := hc.trans_le hmt
  change dist (B / A) a < δ
  rw [Real.dist_eq, show B / A - a = (B - a*A) / A by
    rw [sub_div,mul_div_cancel_right₀ _ ha.ne'],abs_div,abs_of_pos ha,div_lt_iff₀ ha]
  refine (integral_error hwt hjt he).trans_lt ?_
  change ε * (A+1) < δ * A
  change c ≤ A at hmt
  unfold ε
  field_simp
  nlinarith
end
end PolarHeat.Bridge
