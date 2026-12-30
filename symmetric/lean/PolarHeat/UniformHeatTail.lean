/-
After removing the retained levels the rescaled remainder tends to zero uniformly with its spatial derivative.
-/
import PolarHeat.MajorProfile

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (D : Spectrum V ι) {r s t : ℝ} {x v : V}

variable [FiniteDimensional ℝ V]

lemma major_c1 (ht : 0 < t) (x : V) :
    |D.profile t x| + ‖fderiv ℝ (D.profile t) x‖ ≤ 2 * D.majorSeries.value t := by
  have h := D.major_profile ht D x rfl (D.mode_majorSeries x)
  rw [two_mul]
  refine add_le_add h (ContinuousLinearMap.opNorm_le_of_unit_norm
    ((abs_nonneg _).trans h) fun v hv => ?_)
  rw [D.slope ht,Real.norm_eq_abs]
  exact D.major_profile ht _ x rfl (D.step_bound x v hv.le)

/-- Uniform C¹ estimate on the whole flat, at any real cutoff including a multiple level. -/
theorem uniform_tail (r : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ContDiff ℝ ∞ (D.profile t - D.retained r t) ∧
      ∀ x, exp (r*t) * (|(D.profile t - D.retained r t) x| +
          ‖fderiv ℝ (D.profile t - D.retained r t) x‖) < ε := by
  have h := (D.high r).majorSeries_limit (D.high_gt r)
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds (half_pos hε))] with t ht he
  rw [D.remainder r ht]
  refine ⟨(D.high r).spatial ht,fun x => ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((D.high r).major_c1 ht x) (exp_pos _).le)
  rw [mul_left_comm]
  exact (mul_lt_mul_of_pos_left he two_pos).trans_eq (mul_div_cancel₀ ε two_ne_zero)

end
end PolarHeat.Spectrum
