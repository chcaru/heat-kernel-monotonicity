/-
Smooth dependence of the weighted ray integrals in the transport recurrence.
-/
import PolarHeat.PathPrimitive
import PolarHeat.PathSuperposition

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped unitInterval
open MeasureTheory
variable [CompleteSpace F] {f : E → F}

def moment (n : ℕ) (f : E → F) (x : E) : F :=
  ∫ r in (0:ℝ)..1, r^n • f (r • x)

def timePower (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    C(I,E →L[ℝ] E) :=
  ⟨fun t => (t : ℝ)^n • ContinuousLinearMap.id ℝ E,by fun_prop⟩

def ramp : E →L[ℝ] C(I,E) :=
  (act (timePower E 1)).comp (ContinuousLinearMap.const ℝ I)

lemma ramp_apply (x : E) (t : I) : ramp x t = (t:ℝ) • x := by
  change (t:ℝ)^1 • x = _
  rw [pow_one]

theorem moment_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (moment n f) := by
  have hh := (ContinuousMap.evalCLM ℝ (1:I) (M := F)).contDiff.comp
    (integrate.contDiff.comp ((act (timePower F n)).contDiff.comp
    ((post_smooth hf).comp ramp.contDiff)))
  have he : moment n f = (ContinuousMap.evalCLM ℝ (1:I) (M := F)) ∘
      (integrate ∘ ((act (timePower F n)) ∘ (post hf.continuous ∘ ramp))) := by
    funext x
    change _ = primitive (act (timePower F n) (post hf.continuous (ramp x))) 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    let t : I := ⟨r,hr⟩
    change r^n • f (r • x) = ((clamp r:ℝ)^n) • f (ramp x (clamp r))
    rw [ramp_apply,show clamp r = t from Set.projIcc_of_mem _ hr]
  rw [he]
  exact hh
end
end PolarHeat.Geometry
