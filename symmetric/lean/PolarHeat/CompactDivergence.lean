/-
A compactly supported C¹ current has zero integrated divergence.
-/
import PolarHeat.GreenCurrent
import PolarHeat.CompactTranslation

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

open MeasureTheory
variable [MeasurableSpace E] [BorelSpace E] {A : E → E}

theorem integral_direction (ha : ContDiff ℝ 1 A) (hk : HasCompactSupport A) (v : E) :
    Integrable (fun x => ⟪v,fderiv ℝ A x v⟫) ∧ (∫ x, ⟪v,fderiv ℝ A x v⟫) = 0 := by
  have hf : ContDiff ℝ 1 (innerSL ℝ v ∘ A) := (innerSL ℝ v).contDiff.comp ha
  apply Stratum.lip_integral hf.locallyLipschitz (hk.comp_left (map_zero _)) v
  filter_upwards with x
  exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt _ (along (ha.differentiable one_ne_zero x) v)

theorem integral_div (ha : ContDiff ℝ 1 A) (hk : HasCompactSupport A) :
    (∫ x, div A x ∂Measure.addHaar) = 0 := by
  have hz : (∫ x, div A x) = 0 := by
    unfold div
    rw [integral_finsetSum _ (fun i _ => (integral_direction ha hk (e i)).1)]
    exact sum_eq_zero fun i _ => (integral_direction ha hk (e i)).2
  rw [Measure.isAddLeftInvariant_eq_smul (Measure.addHaar : Measure E) volume,
    integral_smul_nnreal_measure,hz,smul_zero]
end Flux
end
end PolarHeat.Geometry
