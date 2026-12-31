/-
The kernel reproduces the identity as a vector integral in the space of harmonics.
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PolarHeat.RoundHarmonicProjectors

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

variable {W : Submodule ℝ C(S V,ℝ)} {K : S V → C(S V,ℝ)}

namespace Reproduces
variable (a : Reproduces W K) [FiniteDimensional ℝ W]
include a

def vector (x : S V) : W := ⟨K x,a.mem x⟩

omit [FiniteDimensional ℝ W] in
theorem continuous : Continuous a.vector := by
  have hc : Continuous K := (ContinuousMap.curry ⟨_,a.cont⟩).continuous
  exact hc.subtype_mk _

omit [FiniteDimensional ℝ W] in
theorem integrable (f : W) :
    Integrable (fun x => f.val x • a.vector x) (uniform V) :=
  (f.val.continuous.smul a.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral (f : W) : (∫ x, f.val x • a.vector x ∂uniform V) = f := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ _
  apply Subtype.ext
  ext1 y
  let L : W →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ y).comp W.subtypeL
  refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) L (a.integrable f)).symm.trans ?_
  refine Eq.trans ?_ (a.reproduces y _ f.property)
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  change f.val x * K x y = K y x * f.val x
  rw [a.flip,mul_comm]

end Reproduces

end
end PolarHeat.Round.Harmonics
