/-
Change of variables between two possibly different Euclidean models.
-/
import PolarHeat.DensityTransform
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Module

open MeasureTheory
open scoped ENNReal

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem change_of_variables (d : finrank ℝ E = finrank ℝ F) {s : Set E}
    {P : E → F} (hs : MeasurableSet s) (hd : ∀ z ∈ s, DifferentiableAt ℝ P z)
    (hi : Set.InjOn P s) (f : F → ℝ≥0∞) :
    ∫⁻ w in P '' s, f w = ∫⁻ z in s,
      ENNReal.ofReal |(relative d (fderiv ℝ P z)).det| * f (P z) := by
  let T := identify d
  let Q := T.symm ∘ P
  have ht : T '' (Q '' s) = P '' s := by
    rw [Set.image_image]
    simp only [Q,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  have hq : ∀ z ∈ s, HasFDerivWithinAt Q (relative d (fderiv ℝ P z)) s z := by
    intro z hz
    exact (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      (hd z hz).hasFDerivAt).hasFDerivWithinAt
  have hiq : Set.InjOn Q s :=
    fun _ h1 _ h2 he => hi h1 h2 (T.symm.injective he)
  rw [← ht,← T.measurePreserving.setLIntegral_comp_emb
    T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hq hiq]
  simp only [Q,Function.comp_apply,T.apply_symm_apply]

end
end PolarHeat.Geometry
