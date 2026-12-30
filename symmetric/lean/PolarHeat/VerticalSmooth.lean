/-
Joint smoothness of partial derivatives and a parameter-preserving path operator.
-/
import PolarHeat.TransportIntegral

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped unitInterval
open MeasureTheory
namespace Family

variable {f : E → E → F}

theorem vertical (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun q : E × E => fderiv ℝ (f q.1) q.2) := by
  let A := ContinuousLinearMap.inr ℝ E E
  have he : (fun q : E × E => fderiv ℝ (f q.1) q.2) =
      fun q => (fderiv ℝ (Function.uncurry f) q).comp A := by
    funext q
    exact (((hf.differentiable (by simp) q).hasFDerivAt.comp q.2
      ((hasFDerivAt_const q.1 q.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id q.2)))).fderiv
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

def partialRamp : (E × E) →L[ℝ] C(I,E × E) :=
  (act (show C(I,(E × E) →L[ℝ] E × E) from
    ⟨fun t => (ContinuousLinearMap.fst ℝ E E).prod 0 +
      (t:ℝ) • ((0 : (E × E) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E E)),
      by fun_prop⟩)).comp (ContinuousLinearMap.const ℝ I)

lemma partialRamp_apply (q : E × E) (t : I) : partialRamp q t = (q.1,(t:ℝ) • q.2) := by
  change (q.1,(0:E)) + (t:ℝ) • ((0:E),q.2) = _
  simp
end Family
end
end PolarHeat.Geometry
