/-
A small compactly supported change of critical levels gives an increasing smooth diffeomorphism.
-/
import ClassicalGroups.LevelValues
import ClassicalGroups.ThinTube

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set



theorem order_smooth_inverse (p : ℝ ≃o ℝ) (hs : ContDiff ℝ ∞ p)
    (hd : ∀ x, 0 < deriv p x) : ContDiff ℝ ∞ p.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x,rfl⟩ := p.surjective y
  have h : IsUnit (fderiv ℝ p x) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have he (a : ℝ) : fderiv ℝ p x a = a * deriv p x := by
      rw [← fderiv_apply_one_eq_deriv,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
    refine ⟨fun a b e => ?_,fun a => ⟨a / deriv p x,?_⟩⟩
    · rw [he,he] at e
      exact mul_right_cancel₀ (hd x).ne' e
    rw [he,div_mul_cancel₀ _ (hd x).ne']
  obtain ⟨g,hg,_,hr⟩ := regular_inverse hs.contDiffAt h
  apply hg.congr_of_eventuallyEq
  filter_upwards [hr] with y hy using p.injective ((p.apply_symm_apply y).trans hy.symm)

theorem real_levels {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ p : ℝ ≃o ℝ, ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ p.symm ∧
      ∀ x, p x = x + t * c x := by
  obtain ⟨C,hC⟩ := hs.deriv.exists_bound_of_continuous (hc.continuous_deriv (by simp))
  have e : ∀ᶠ t in 𝓝 (0:ℝ), |t| * C < 1 :=
    (continuousAt_id.abs.mul continuousAt_const).eventually (gt_mem_nhds (by simp))
  filter_upwards [e] with t ht
  let f := fun x => x + t * c x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.mul hc)
  have h (x : ℝ) : 0 < deriv f x := by
    have he : deriv f x = 1 + t * deriv c x := ((hasDerivAt_id' x).add
      (((hc.differentiable (by simp)) x).hasDerivAt.const_mul t)).deriv
    have hb : |t * deriv c x| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)) ht
    rw [he]
    linarith [(abs_lt.mp hb).1]
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hc.continuous
  have bound (x : ℝ) : |t * c x| ≤ |t| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  have onto : Function.Surjective f := by
    intro y
    have hn := (abs_nonneg _).trans (bound y)
    have hab : y - |t| * B ≤ y + |t| * B := by linarith
    have hy : y ∈ Icc (f (y - |t| * B)) (f (y + |t| * B)) := by
      unfold f
      exact ⟨by linarith [(abs_le.mp (bound (y - |t| * B))).2],
        by linarith [(abs_le.mp (bound (y + |t| * B))).1]⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hf.continuous.continuousOn hy
    exact ⟨x,hx⟩
  let p := StrictMono.orderIsoOfSurjective f (strictMono_of_deriv_pos h) onto
  exact ⟨p,hf,order_smooth_inverse p hf h,fun _ => rfl⟩
end
end HeatKernel.ClassicalGroups.Matching
