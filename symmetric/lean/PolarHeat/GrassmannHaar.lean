/-
Haar probability for the rotation action, with no choice of normalization left open.
-/
import PolarHeat.GrassmannCompact
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

scoped instance soSpace : MeasurableSpace SO := borel SO
scoped instance soBorel : BorelSpace SO := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts SO :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def probability : Measure SO := Measure.haarMeasure whole

scoped instance soProbability : IsProbabilityMeasure probability :=
  ⟨Measure.haarMeasure_self (K₀ := whole)⟩

scoped instance soHaar : probability.IsHaarMeasure := by
  unfold probability
  infer_instance

theorem left {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : SO → V) (g : SO) :
    ∫ h, f (g*h) ∂probability = ∫ h, f h ∂probability :=
  integral_mul_left_eq_self _ _

end
end PolarHeat.Grassmann
