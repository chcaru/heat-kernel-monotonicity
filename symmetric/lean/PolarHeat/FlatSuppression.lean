/-
Uniform exponentially small estimates for the normalized tail of the periodization.
-/
import PolarHeat.FlatWalkKernel
import PolarHeat.InitialBound

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace


open Module MeasureTheory

variable {ι : Type} [Fintype ι]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℝ V) {s t : ℝ}


lemma normalize (ht : 0 < t) :
    scale b t = scale b (1/4) * ((4*t)⁻¹)^((finrank ℝ V:ℝ)/2) := by
  unfold scale poissFactor gaussFactor
  rw [div_rpow pi_nonneg]
  · norm_num
    ring
  · positivity

lemma suppress {d : ℝ} (hd : 0 < d) (M : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), scale b t * (exp (-(d/2)*(4*t)⁻¹)*M) ≤ t^2 := by
  let k := (finrank ℝ V:ℝ)/2
  have h : Tendsto (fun s : ℝ => s^(k+2) * exp (-(d/2)*s) * (16*scale b (1/4)*M))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k+2) _ (half_pos hd)).mul_const
        (16*scale b (1/4)*M)
  have hs : Tendsto (fun t : ℝ => (4*t)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv_rev,mul_comm] using
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < (4:ℝ)⁻¹ by norm_num))
  filter_upwards [(h.comp hs).eventually_lt_const zero_lt_one,self_mem_nhdsWithin]
    with t ht hp
  change 0 < t at hp
  dsimp only [Function.comp_apply] at ht
  rw [rpow_add (by positivity : 0 < (4*t)⁻¹),rpow_two] at ht
  rw [normalize b hp]
  apply le_of_mul_le_mul_left _ (show 0 < 16*((4*t)⁻¹)^2 by positivity)
  convert ht.le using 1
  · unfold k;ring
  · field_simp
    ring


omit [MeasurableSpace V] [BorelSpace V] in
lemma uniform_major : ∃ M, ∀ x : V, theta (periods b) 1 x ≤ M := by
  obtain ⟨f,hf⟩ := wrap_descend b one_pos
  refine ⟨‖f‖,fun x => ?_⟩
  have h := f.norm_coe_le_norm (wrap b x)
  rw [hf,Complex.norm_real,Real.norm_of_nonneg (theta_positive _ one_pos _).le] at h
  exact h

lemma missing {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (x : V) (f : periods b → ℝ),
      Summable f → (∀ z, f z = 0 ∨
        (f z = bell (4*t)⁻¹ (x-z) ∧ d ≤ ‖x-z‖^2)) →
      scale b t * (∑' z,f z) ≤ t^2 := by
  obtain ⟨M,hM⟩ := uniform_major b
  filter_upwards [suppress b hd M,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))]
    with t ht hp hq x f hf hz
  change 0 < t at hp
  apply le_trans _ ht
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left (hM x) (exp_pos _).le)) (scale_pos b hp).le
  rw [theta,← tsum_mul_left]
  apply hf.tsum_le_tsum _ ((gaussian_sum (periods b) x one_pos).mul_left _)
  intro z
  rcases hz z with h|⟨h,hl⟩
  · rw [h];positivity
  rw [h,bell,← Real.exp_add,Real.exp_le_exp]
  have hs : 2 ≤ (4*t)⁻¹ := (le_inv_comm₀ (by norm_num) (by positivity)).mpr (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ (4*t)⁻¹ - 2 by linarith) (sq_nonneg ‖x-z‖),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (4*t)⁻¹ by positivity)]
end
end PolarHeat.FlatLaw
