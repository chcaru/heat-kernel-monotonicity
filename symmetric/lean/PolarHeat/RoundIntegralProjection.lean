/-
Project arbitrary continuous data by integration against the zonal harmonic.
-/
import PolarHeat.RoundOrthonormalSum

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

def project (f : C(S V,ℝ)) : W := ∫ x, f x • a.vector x ∂uniform V

theorem project_apply (f : C(S V,ℝ)) (y : S V) :
    (a.project f).val y = mean (K y * f) := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ _
  have hi := (f.continuous.smul a.continuous).integrable_of_hasCompactSupport
    (μ:=uniform V) (HasCompactSupport.of_compactSpace _)
  let L : W →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ y).comp W.subtypeL
  refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) L hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.smul_apply',map_smul]
  change f x * K x y = K y x * f x
  rw [a.flip,mul_comm]

theorem perpendicular (f : C(S V,ℝ)) (g : W) :
    mean (((a.project f).val - f) * g.val) = 0 := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ _
  have hi := (f.continuous.smul a.continuous).integrable_of_hasCompactSupport
    (μ:=uniform V) (HasCompactSupport.of_compactSpace _)
  let L : W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun u : W => mean (u.val * g.val)
    map_add' := fun u v => by simp only [Submodule.coe_add,add_mul,map_add]
    map_smul' := fun r u => by simp }
  rw [sub_mul,map_sub,sub_eq_zero]
  refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) L hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.smul_apply',map_smul]
  change f x * mean (K x * g.val) = f x * g.val x
  rw [a.reproduces _ _ g.property]

end Reproduces
end
end PolarHeat.Round.Harmonics
