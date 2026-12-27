/-
Ordinary C¹ curves on a closed interval satisfy the entrywise
definitions, with the length obtained by integrating the norm of the
within-derivative. The endpoints need no differentiable extension.
-/
import MetricHeat.Push
import FirstFoot.LengthIntegral

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Real Set MeasureTheory

theorem speed_continuous (n : ℕ) : Continuous (fun X : Mat n => √(speedSq X)) := by
  simp only [← dot_self,← dotL_apply]
  exact ((dotL n).continuous.clm_apply continuous_id).sqrt

theorem velocity {f : ℝ → Mat n} {s : ℝ} {V : Mat n} (hd : HasDerivAt f V s) :
    VelocityAt f V s := by
  intro i j
  exact (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd

def curveSpeed (f : ℝ → Mat n) (s : ℝ) :=
  √(speedSq (derivWithin f (Icc (0:ℝ) 1) s))

theorem closedSpeed {f : ℝ → Mat n} (hc : ContDiffOn ℝ 1 f (Icc (0:ℝ) 1)) :
    ContinuousOn (curveSpeed f) (Icc (0:ℝ) 1) :=
  (speed_continuous n).comp_continuousOn
    (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)

theorem closedLength {f : ℝ → Mat n} (hg : WithinSU f)
    (hc : ContDiffOn ℝ 1 f (Icc (0:ℝ) 1)) :
    HasLength f (∫ s in (0:ℝ)..1, curveSpeed f s) := by
  refine integral_length (V := derivWithin f (Icc 0 1)) hg (fun i j => ?_) ∅
    ((closedSpeed hc).integrableOn_Icc) (fun s hs _ => ?_)
  · exact (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous.comp_continuousOn hc.continuousOn
  have hm := Icc_mem_nhds hs.1 hs.2
  have hd := (hc.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt hm
  exact ⟨velocity (by rw [derivWithin_of_mem_nhds hm]; exact hd.hasDerivAt),
    (closedSpeed hc).continuousAt hm⟩

end
end HeatKernel.FirstFoot.MetricHeat
