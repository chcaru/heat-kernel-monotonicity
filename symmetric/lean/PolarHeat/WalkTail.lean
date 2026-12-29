/-
Exponential tails and a uniform approximate identity on the compact space.
-/
import PolarHeat.MetricGaussian

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


variable [μ.IsOpenPosMeasure]

lemma Uniform.tail (u : Uniform μ) {δ : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, δ ≤ dist x y → density μ h x y ≤ ε := by
  rcases isEmpty_or_nonempty X with ha|ha
  · exact Eventually.of_forall fun x y => isEmptyElim y
  obtain ⟨a⟩ := ha
  have hp : 0 < μ.real (ball a (δ/2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ a (half_pos hd)).ne' (measure_ne_top _ _)
  have hh := (Bridge.exponential_decay (show 0 < δ^2-(δ/2)^2 by nlinarith)).eventually
    (gt_mem_nhds (mul_pos he hp))
  filter_upwards [hh,self_mem_nhdsWithin] with h ht ht' x y hy
  change 0 < h at ht'
  rw [density,u h ht' x a]
  refine le_trans (div_le_div_of_nonneg_left (positive h x y).le
    (mul_pos hp (exp_pos _)) (volume_lower (half_pos hd) ht' a)) ?_
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.le (exp_pos _).le)
  rw [bump,← exp_add,exp_le_exp,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith [(sq_le_sq₀ hd.le dist_nonneg).mpr hy]

lemma bounded {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : Y → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, |f y| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun y => (Real.norm_eq_abs _).symm.trans_le ((hC _ (Set.mem_univ y)).trans (le_max_left _ _))⟩

lemma Uniform.approx (u : Uniform μ) (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, |step μ h f x - f x| ≤ ε := by
  obtain ⟨δ,hd,hs⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (half_pos he)
  obtain ⟨C,hC,hb⟩ := bounded hf
  filter_upwards [u.tail hd (show 0 < ε/2/(2*C) by positivity)] with h ht x
  have hi := int (row μ h x) μ
  have hj : Integrable (fun y => density μ h x y * f y) μ :=
    int ((row μ h x).mul hf) μ
  have hm : ∀ y, |density μ h x y * f y - f x * density μ h x y| ≤
      ε/2 * (density μ h x y + 1) := by
    intro y
    have hp := density_pos μ h x y
    rw [mul_comm (f x),← mul_sub,abs_mul,abs_of_pos hp,mul_add,mul_one]
    rcases lt_or_ge (dist x y) δ with h0|h0
    · have h' : |f y - f x| ≤ ε/2 := by
        simpa [Real.dist_eq,abs_sub_comm] using (hs h0).le
      rw [mul_comm (ε/2)]
      exact (mul_le_mul_of_nonneg_left h' hp.le).trans (le_add_of_nonneg_right (half_pos he).le)
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (half_pos he).le hp.le))
    have hd' := (le_div_iff₀ (by positivity)).mp (ht _ _ h0)
    exact (mul_le_mul_of_nonneg_left (show |f y - f x| ≤ 2*C by
      linarith [abs_sub (f y) (f x),hb y,hb x]) hp.le).trans hd'
  have hi' := Bridge.integral_error hi hj hm
  rw [mass,mul_one] at hi'
  exact hi'.trans (le_of_eq (by ring))
end
end PolarHeat.Walk
