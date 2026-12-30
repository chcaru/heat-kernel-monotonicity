/-
Uniform domination of the full spatial profile and the series of its directional derivatives.
-/
import PolarHeat.MajorSeries

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} (D : Spectrum V ι) {r s t : ℝ} {x v : V}

variable [FiniteDimensional ℝ V]

lemma step_bound (x v : V) (hv : ‖v‖ ≤ 1) (i : ι) :
    |(D.step (0,v)).mode x i| ≤ D.majorSeries.coeff i := by
  refine ((D.step (0,v)).mode_estimate x i).trans ?_
  change ‖D.coeff i * D.phase i (0,v)‖ ≤ ‖D.coeff i‖ * (1+(D.rate i + ‖D.freq i‖))
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((D.phase i).le_opNorm _).trans ?_
  have hp : ‖((0:ℝ),v)‖ ≤ 1 := by simp [Prod.norm_def,hv]
  exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans
    ((D.phase_norm i).trans (le_add_of_nonneg_left one_pos.le))

theorem major_profile (ht : 0 < t) (E : Spectrum V ι) (x : V)
    (hr : E.rate = D.rate) (h : ∀ i, |E.mode x i| ≤ D.majorSeries.coeff i) :
    |E.profile t x| ≤ D.majorSeries.value t := by
  have ha := (E.series x).summable t ht
  have hb := D.majorSeries.summable t ht
  rw [E.value ht,HeatSeries.value,HeatSeries.value,← Real.norm_eq_abs]
  apply le_trans (norm_tsum_le_tsum_norm ha.norm)
  apply Summable.tsum_le_tsum _ ha.norm hb
  intro i
  change ‖E.mode x i * exp (-E.rate i * t)‖ ≤ _ * exp (-D.rate i * t)
  rw [hr,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h i) (exp_pos _).le

end
end PolarHeat.Spectrum
