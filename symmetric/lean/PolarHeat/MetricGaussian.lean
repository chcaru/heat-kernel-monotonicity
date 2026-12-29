/-
The normalized distance-Gaussian averaging operator. This auxiliary
operator only needs the metric and the invariant probability.
-/
import PolarHeat.HeatUpper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


def bump (h : ℝ) (x y : X) := exp (-(dist x y)^2/(4*h))
def volumeAt (μ : Measure X) (h : ℝ) (x : X) := ∫ y,bump h x y ∂μ
def density (μ : Measure X) (h : ℝ) (x y : X) := bump h x y / volumeAt μ h x
def step (μ : Measure X) (h : ℝ) (f : X → ℝ) (x : X) := ∫ y, density μ h x y * f y ∂μ

def Uniform (μ : Measure X) : Prop :=
  ∀ h, 0 < h → ∀ x y, volumeAt μ h x = volumeAt μ h y

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma positive (h : ℝ) (x y : X) : 0 < bump h x y := exp_pos _

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma continuous_bump (h : ℝ) : Continuous (Function.uncurry (bump (X := X) h)) := by
  unfold Function.uncurry bump
  fun_prop

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma bump_row (h : ℝ) (x : X) : Continuous (bump h x) := by
  unfold bump;fun_prop

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma row (μ : Measure X) (h : ℝ) (x : X) : Continuous (density μ h x) :=
  (bump_row h x).div_const _

lemma int {f : X → ℝ} (hc : Continuous f) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable f μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma volume_lower {r : ℝ} (hr : 0 < r) (hh : 0 < h) (x : X) :
    μ.real (ball x r) * exp (-r^2/(4*h)) ≤ volumeAt μ h x := by
  unfold volumeAt
  have hi := int (bump_row h x) μ
  refine (setIntegral_ge_of_const_le measurableSet_ball (measure_ne_top _ _)
    (fun y hy => ?_) hi.integrableOn).trans (setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun y => (positive h x y).le))
  rw [bump,exp_le_exp,dist_comm]
  exact div_le_div_of_nonneg_right
    (neg_le_neg ((sq_le_sq₀ dist_nonneg hr.le).mpr (mem_ball.mp hy).le)) (by positivity)

variable [μ.IsOpenPosMeasure]

lemma volume_pos (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (h : ℝ) (x : X) :
    0 < volumeAt μ h x :=
  integral_pos_of_integrable_nonneg_nonzero (bump_row h x) (int (bump_row h x) μ)
    (fun y => (positive h x y).le) (positive h x x).ne'

lemma density_pos (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (h : ℝ) (x y : X) :
    0 < density μ h x y := div_pos (positive h x y) (volume_pos μ h x)

lemma mass (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (h : ℝ) (x : X) :
    ∫ y, density μ h x y ∂μ = 1 := by
  rw [show density μ h x = fun y => bump h x y / volumeAt μ h x from rfl,integral_div]
  exact div_self (volume_pos μ h x).ne'

lemma contraction (h : ℝ) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, |f x-g x| ≤ C) (x : X) :
    |step μ h f x - step μ h g x| ≤ C := by
  have hc := row μ h x
  have ha : Integrable (fun y => density μ h x y * f y) μ := int (hc.mul hf) μ
  have hb : Integrable (fun y => density μ h x y * g y) μ := int (hc.mul hg) μ
  rw [step,step,← integral_sub ha hb,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, density μ h x y * C ∂μ := by
      refine integral_mono (ha.sub hb).norm ((int hc μ).mul_const _) ?_
      intro y
      change ‖density μ h x y * f y - density μ h x y * g y‖ ≤ _
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos _ _ _ _)]
      exact mul_le_mul_of_nonneg_left (he y) (density_pos _ _ _ _).le
    _ = C := by rw [integral_mul_const,mass,one_mul]

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
lemma Uniform.joint (u : Uniform μ) (ht : 0 < t) :
    Continuous (Function.uncurry (density μ t)) := by
  rcases isEmpty_or_nonempty X with he|hn
  · exact continuous_iff_continuousAt.mpr fun z => isEmptyElim z.1
  obtain ⟨x⟩ := hn
  have hg := (continuous_bump (X := X) t).div_const (volumeAt μ t x)
  exact hg.congr fun z => by simp [Function.uncurry,density,u _ ht _ x]

omit [μ.IsOpenPosMeasure] in
lemma Uniform.continuous (u : Uniform μ) (ht : 0 < t) (hf : Continuous f) :
    Continuous (step μ t f) := by
  have hg : Continuous (fun p : X × X => density μ t p.1 p.2 * f p.2) :=
    (u.joint ht).mul (hf.comp continuous_snd)
  simpa only [setIntegral_univ] using! continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun x y => density μ t x y * f y) hg isCompact_univ
end
end PolarHeat.Walk
