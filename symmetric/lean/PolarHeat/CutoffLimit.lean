/-
Remove a dilated cutoff and its directional derivative in an integrable identity.
-/
import PolarHeat.WallPerpendicular
import PolarHeat.MomentDerivative

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {b : ContDiffBump (0:V)} {ℓ : V →L[ℝ] ℝ}

theorem integral_dilate (hf : Integrable f) (hg : Integrable g) (v : V)
    (b : ContDiffBump (0:V)) :
    Tendsto (fun t : ℝ => ∫ x,
      f x * b (t • x) + g x * (t * D v (⇑b) (t • x)))
      (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  have hd := (smoothD b.contDiff v).continuous
  obtain ⟨C,hC⟩ := (b.hasCompactSupport.fderiv_apply ℝ v).exists_bound_of_continuous hd
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ + ‖g x‖ * C)
  · exact Eventually.of_forall fun t =>
      (hf.aestronglyMeasurable.mul (b.continuous.comp (by fun_prop)).aestronglyMeasurable).add
        (hg.aestronglyMeasurable.mul (continuous_const.mul
          (hd.comp (by fun_prop))).aestronglyMeasurable)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with t ht ht'
    apply Eventually.of_forall
    intro x
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_of_nonneg b.nonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) b.le_one
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (le_of_lt (show 0 < t from ht'))]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (le_of_lt ht)).trans (hC _)) (norm_nonneg _)
  · exact hf.norm.add (hg.norm.mul_const _)
  apply Eventually.of_forall
  intro x
  have hc : Continuous (fun t : ℝ => f x * b (t • x) + g x * (t * D v (⇑b) (t • x))) :=
    (continuous_const.mul (b.continuous.comp (by fun_prop))).add
      (continuous_const.mul (continuous_id'.mul (hd.comp (by fun_prop))))
  have h0 : b (0:V) = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  simpa [h0] using! (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
end
end PolarHeat.Stratum
