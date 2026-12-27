/-
An integrable bound on a single complex ball controls the entire
Taylor series of an integral. The resulting series has Bochner
integrals of multilinear maps as its coefficients.
-/
import AnalyticMix.Parameters

open Finset Filter Real
open scoped Topology ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Metric MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {F : ℝ → E → ℂ} {S : Set ℝ} {ν : Measure ℝ} {w : ℝ → ℝ} {r : ℝ}

open scoped NNReal ENNReal

def integrated (F : ℝ → E → ℂ) (μ : Measure ℝ) : FormalMultilinearSeries ℂ E ℂ :=
  fun k => ∫ t, coeff (F t) k ∂μ

omit [ProperSpace E] in
theorem convergence_radius (h : ∀ t ∈ S, ContDiff ℂ ∞ (F t))
    (hs : MeasurableSet S) (hr : 0 < r)
    (hw : Integrable w (ν.restrict S))
    (hb : ∀ t ∈ S, ∀ z ∈ closedBall (0:E) r, ‖F t z‖ ≤ w t)
    (R : ℝ≥0) (hR : (R:ℝ) = (rate r)⁻¹) :
    (R:ℝ≥0∞) ≤ (integrated F (ν.restrict S)).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ (∫ t in S, w t ∂ν)
  intro k
  have hh : ‖integrated F (ν.restrict S) k‖ ≤ (∫ t in S, w t ∂ν) * rate r ^ k := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hw.mul_const _)
    exact (ae_restrict_mem hs).mono fun t ht => coeff_bound (h t ht) hr (hb t ht) k
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg R.coe_nonneg _)).trans ?_
  rw [mul_assoc,← mul_pow,hR,mul_inv_cancel₀ (rate_pos hr).ne',one_pow,mul_one]

theorem analytic_integral (h : ∀ t ∈ S, ContDiff ℂ ∞ (F t))
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hs : MeasurableSet S) (hr : 0 < r)
    (hw : Integrable w (ν.restrict S))
    (hb : ∀ t ∈ S, ∀ z ∈ closedBall (0:E) r, ‖F t z‖ ≤ w t) :
    AnalyticAt ℂ (fun z => ∫ t in S, F t z ∂ν) 0 := by
  have hp := rate_pos hr
  let R : ℝ≥0 := ⟨(rate r)⁻¹,(inv_pos.mpr hp).le⟩
  have hR : 0 < R := inv_pos.mpr hp
  refine ⟨integrated F (ν.restrict S),R,convergence_radius h hs hr hw hb _ rfl,
    by exact_mod_cast hR,?_⟩
  intro z hz
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hz
  rw [zero_add]
  have hj := coeff_integrable h hc hs hr hw hb
  let a := rate r * ‖z‖
  have ha : 0 ≤ a := mul_nonneg hp.le (norm_nonneg _)
  have ha' : a < 1 := by
    unfold a
    exact (mul_lt_mul_of_pos_left hz hp).trans_eq (mul_inv_cancel₀ hp.ne')
  let d := fun k t => coeff (F t) k (fun _ => z)
  have hi (k : ℕ) : Integrable (d k) (ν.restrict S) :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ (fun _ => z)).integrable_comp (hj k)
  have hx (k : ℕ) (t : ℝ) (ht : t ∈ S) : ‖d k t‖ ≤ w t * a^k := by
    have hl := (coeff (F t) k).le_opNorm (fun _ => z)
    rw [Finset.prod_const,card_univ,Fintype.card_fin] at hl
    refine hl.trans ?_
    rw [show a = rate r * ‖z‖ from rfl,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_bound (h t ht) hr (hb t ht) k) (by positivity)
  have hsum : Summable (fun k => ∫ t in S, ‖d k t‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => ?_) ((summable_geometric_of_lt_one ha ha').mul_left (∫ t in S, w t ∂ν))
    rw [← integral_mul_const]
    exact integral_mono_ae (hi k).norm (hw.mul_const _) ((ae_restrict_mem hs).mono (hx k))
  have he : (∫ t in S, ∑' k, d k t ∂ν) = ∫ t in S, F t z ∂ν :=
    integral_congr_ae ((ae_restrict_mem hs).mono fun t ht =>
      (diagonal_series (h t ht) z).tsum_eq)
  rw [← he]
  refine (hasSum_integral_of_summable_integral_norm hi hsum).congr_fun fun k => ?_
  exact ContinuousMultilinearMap.integral_apply (hj k) (fun _ => z)

end
end HeatKernel.FirstFoot.AnalyticMix
