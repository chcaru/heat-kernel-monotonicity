/-
Invertible linearization of the integral equation at an equilibrium with square-zero derivative.
-/
import PolarHeat.PathSuperposition
import PolarHeat.IntegralShear

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open MeasureTheory
open scoped unitInterval

variable [CompleteSpace E]


variable {f : E → E} {a : E} {A : E →L[ℝ] E}

def defect (hf : Continuous f) (u : C(I,E)) := u - integrate (post hf u)

lemma defect_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (defect hf.continuous) :=
  contDiff_id.sub (integrate.contDiff.comp (post_smooth hf))

lemma defect_const (hf : Continuous f) (h : f a = 0) :
    defect hf (ContinuousMap.const I a) = ContinuousMap.const I a := by
  have he : post hf (ContinuousMap.const I a) = 0 := by ext; exact h
  rw [defect,he,map_zero,sub_zero]

lemma defect_deriv (hf : ContDiff ℝ ∞ f) (hd : HasFDerivAt f A a)
    (hn : ∀ u, A (A u) = 0) :
    HasFDerivAt (defect hf.continuous)
      ((shear (integralPart A) (square_zero A hn)) : C(I,E) →L[ℝ] C(I,E))
      (ContinuousMap.const I a) := by
  let c := ContinuousMap.const I a
  have hp : HasFDerivAt (post hf.continuous) (A.compLeftContinuous ℝ I) c := by
    have ht := post_deriv hf c
    convert ht using 1
    ext u t
    change A (u t) = fderiv ℝ f a (u t)
    rw [hd.fderiv]
  exact (hasFDerivAt_id (𝕜 := ℝ) c).sub ((integrate (E := E)).hasFDerivAt.comp c hp)

end
end PolarHeat.Geometry
