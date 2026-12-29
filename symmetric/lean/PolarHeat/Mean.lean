/-
The pushforward density of Lebesgue measure gives the reciprocal
cell volume. Relate the mean on the unit torus to a cell integral.
-/
import PolarHeat.Wrap
import Mathlib.MeasureTheory.Measure.Haar.Unique

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

variable [MeasurableSpace V] [BorelSpace V]

def density : NNReal :=
  Measure.addHaarScalarFactor (Measure.map (chart b).symm volume) (volume : Measure V)

omit [DecidableEq ι] in
lemma density_pos : 0 < density b :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

omit [DecidableEq ι] [MeasurableSpace V] [BorelSpace V] in
lemma chart_cell :
    (chart b).symm ⁻¹' ZSpan.fundamentalDomain b =
    {y : ι → ℝ | ∀ i, y i ∈ Set.Ioc (-1 : ℝ) (-1 + 1)} := by
  ext y
  simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  have he := congrFun ((chart b).apply_symm_apply y) i
  rw [chart_apply] at he
  rw [Set.mem_Ico, Set.mem_Ioc]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

-- Match the probability measure in UnitAddTorus.mFourierCoeff.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

omit [DecidableEq ι] in
theorem mean (g : UnitAddTorus ι → ℂ) :
    (∫ y, g y) = (density b : ℝ) • ∫ x in ZSpan.fundamentalDomain b, g (wrap b x) := by
  have h : Measure.map (chart b).symm volume = density b • (volume : Measure V) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have he := (chart b).symm.toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := volume) (fun x => g (wrap b x)) (ZSpan.fundamentalDomain b)
  change (∫ x in ZSpan.fundamentalDomain b, g (wrap b x) ∂Measure.map (chart b).symm volume) =
    ∫ y in (chart b).symm ⁻¹' ZSpan.fundamentalDomain b, g (wrap b ((chart b).symm y)) at he
  rw [h, Measure.restrict_smul, integral_smul_nnreal_measure, chart_cell] at he
  refine (UnitAddTorus.integral_preimage g (fun _ => -1)).trans ?_
  have hg (y : ι → ℝ) : wrap b ((chart b).symm y) = fun i => (y i : UnitAddCircle) := by
    unfold wrap
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [hg] at he
  exact he.symm


omit [DecidableEq ι] in
lemma coefficient (f : UnitAddTorus ι → ℂ) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff f n = (density b : ℝ) •
      ∫ x in ZSpan.fundamentalDomain b, UnitAddTorus.mFourier (-n) (wrap b x) * f (wrap b x) :=
  mean b (fun y => UnitAddTorus.mFourier (-n) y * f y)
end
end PolarHeat
