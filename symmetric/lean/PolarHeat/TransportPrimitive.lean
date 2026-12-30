/-
Removal of the apparent singularity in the zeroth transport equation by a second ray integral.
-/
import PolarHeat.TransportEquation

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped unitInterval
open MeasureTheory
variable [CompleteSpace F] {f : E → F}

def radialPrimitive (f : E → F) (x : E) :=
  moment 0 (moment 0 (fderiv ℝ f)) x x

lemma moment_gradient (hf : ContDiff ℝ ∞ f) (x : E) :
    moment 0 (fderiv ℝ f) x x = f x - f 0 := by
  have hc : Continuous (fun r : ℝ => fderiv ℝ f (r • x)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.comp (continuous_id.smul continuous_const)
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (r • x) x) r :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (show HasDerivAt (fun s : ℝ => s • x) x r by
        simpa using (hasDerivAt_id' r).smul_const x)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun r _ => hd r) ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  rw [one_smul,zero_smul] at he
  have hh := (ContinuousLinearMap.apply ℝ F x).intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 1)
  simp only [moment,pow_zero,one_smul]
  exact hh.symm.trans he

lemma radialPrimitive_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialPrimitive f) :=
  (moment_smooth (moment_smooth (hf.fderiv_right (m := ∞) (by simp)) 0) 0).clm_apply contDiff_id

lemma radialPrimitive_equation (hf : ContDiff ℝ ∞ f) (x : E) :
    fderiv ℝ (radialPrimitive f) x x = f x - f 0 := by
  have ha := moment_smooth (hf.fderiv_right (m := ∞) (by simp)) 0
  have hb := ((moment_smooth ha 0).differentiable (by simp) x).hasFDerivAt
  unfold radialPrimitive
  erw [(hb.clm_apply (hasFDerivAt_id x)).fderiv,← moment_gradient hf]
  have hh := DFunLike.congr_fun (moment_equation ha 0 x) x
  simpa [add_comm] using hh
end
end PolarHeat.Geometry
