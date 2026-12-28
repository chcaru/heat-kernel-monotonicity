/-
Smooth dependence of an interval integral on finite-dimensional parameters.
-/
import ClassicalGroups.CentralTransition
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


open MeasureTheory

def partialMap (f : E × ℝ → F) (z : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem partialMap_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialMap f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞:WithTop ℕ∞))).clm_comp contDiff_const

theorem partialMap_deriv {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (x : E) (s : ℝ) :
    HasFDerivAt (fun y => f (y,s)) (partialMap f (x,s)) x := by
  have h : HasFDerivAt (fun y => (y,s)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
    simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x (𝕜 := ℝ))
  exact ((hf.differentiable (by simp) _).hasFDerivAt).comp x h

variable [FiniteDimensional ℝ E]

theorem integral_deriv {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, f (y,s))
      (∫ s in (0:ℝ)..1, partialMap f (x,s)) x := by
  have hc := (partialMap_smooth hf).continuous
  have h (y : E) : Continuous (fun t => f (y,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hc.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => f (y,s)) (F' := fun y s => partialMap f (y,s)) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (h y).aestronglyMeasurable) ((h x).intervalIntegrable _ _)
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun s hs y hy => hB (y,s) ⟨hy,?_⟩)
    (continuous_const.intervalIntegrable _ _) (ae_of_all _ fun s _ y _ => partialMap_deriv hf y s)
  rw [Set.uIoc_of_le zero_le_one] at hs
  exact Set.Ioc_subset_Icc_self hs


theorem integral_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ s in (0:ℝ)..1, f (x,s)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    simpa using (show Differentiable ℝ (fun x => ∫ s in (0:ℝ)..1, f (x,s)) from
      fun x => (integral_deriv hf x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integral_deriv hf x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun x => ∫ s in (0:ℝ)..1, f (x,s)) =
      (fun x => ∫ s in (0:ℝ)..1, partialMap f (x,s)) from
        funext fun x => (integral_deriv hf x).fderiv]
    exact ih (partialMap_smooth hf)
end
end HeatKernel.FirstFoot.Branches
