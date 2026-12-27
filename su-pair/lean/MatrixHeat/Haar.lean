/-
Haar probability on SU(n), with the Borel sets of the operator
norm topology. Compactness gives invariance under right translations.
-/
import MatrixHeat.Compact
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory MeasureTheory.Measure

variable {n : ℕ} {u : Vec n} {t : ℝ}

scoped instance su_measurable : MeasurableSpace (SU n) := borel _

scoped instance su_borel : BorelSpace (SU n) := ⟨rfl⟩

scoped instance su_top_group : IsTopologicalGroup (SU n) where
  continuous_inv := (continuous_subtype_val.star).subtype_mk _

def volumeSet (hn : 0 < n) : TopologicalSpace.PositiveCompacts (SU n) :=
  letI := su_compact hn
  ⊤

def haar (hn : 0 < n) : Measure (SU n) := haarMeasure (volumeSet hn)

instance haar_probability (hn : 0 < n) : IsProbabilityMeasure (haar hn) :=
  ⟨haarMeasure_self (K₀ := volumeSet hn)⟩

instance haar_haar (hn : 0 < n) : IsHaarMeasure (haar hn) :=
  isHaarMeasure_haarMeasure _

instance haar_right (hn : 0 < n) : IsMulRightInvariant (haar hn) := by
  letI := su_compact hn
  constructor
  intro g
  let μ := (haar hn).map (· * g)
  have hm : IsProbabilityMeasure μ := isProbabilityMeasure_map
    (continuous_id.mul (continuous_const (y := g))).aemeasurable
  have hu : μ (volumeSet hn) = 1 := measure_univ
  exact (haarMeasure_unique μ (volumeSet hn)).trans (by rw [hu,one_smul]; rfl)

theorem haar_integrable (hn : 0 < n) {E : Type} [NormedAddCommGroup E] {f : SU n → E}
    (hf : Continuous f) : Integrable f (haar hn) := by
  letI := su_compact hn
  exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)

end
end HeatKernel.FirstFoot.MatrixHeat
