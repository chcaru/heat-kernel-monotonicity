/-
Naturality of the integrated derivative under linear changes of coordinates.
-/
import ClassicalGroups.QuadraticDivision

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem chord_apply {f : V → E} (hf : ContDiff ℝ ∞ f) (v w : V) :
    chord f 0 v w = ∫ t in (0:ℝ)..1, fderiv ℝ f (t • v) w := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (t • v)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.comp (by fun_prop)
  simp only [chord,zero_add,ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]

omit [FiniteDimensional ℝ V] in
theorem chord_equiv {f g : V → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A : V →L[ℝ] V) (B : E →L[ℝ] E) (he : ∀ v, g (A v) = B (f v)) (v w : V) :
    chord g 0 (A v) (A w) = B (chord f 0 v w) := by
  letI := FiniteDimensional.complete ℝ E
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (t • v) w) :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp (show Continuous
      (fun t : ℝ => t • v) by fun_prop)).clm_apply continuous_const
  rw [chord_apply hg,chord_apply hf,← B.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro t _
  have h := ((hg.differentiable (by simp)) (A (t • v))).hasFDerivAt.comp
    (t • v) A.hasFDerivAt
  rw [show g ∘ A = B ∘ f from funext he] at h
  dsimp only
  rw [← map_smul]
  exact DFunLike.congr_fun (h.unique (B.hasFDerivAt.comp (t • v)
    (((hf.differentiable (by simp)) (t • v)).hasFDerivAt))) w
end
end HeatKernel.ClassicalGroups.Matching
