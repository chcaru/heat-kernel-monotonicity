/-
The integral of the diagonal is the exact dimension, by summing the coordinates of a finite basis.
-/
import PolarHeat.RoundVectorProjection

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

theorem trace : (∫ x, K x x ∂uniform V) = finrank ℝ W := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ _
  let b := Module.finBasis ℝ W
  let L := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let F := fun i x => L i ((b i).val x • a.vector x)
  have ht (i) : (∫ x, F i x ∂uniform V) = 1 := by
    have hu := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) (L i) (a.integrable (b i))
    refine hu.trans ((congrArg (L i) (a.integral (b i))).trans ?_)
    change b.repr (b i) i = 1
    simp
  have he (x) : K x x = ∑ i, F i x := by
    let U : W →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x).comp W.subtypeL
    have hu := congrArg U (b.sum_repr (a.vector x))
    rw [map_sum] at hu
    refine Eq.trans hu.symm (sum_congr rfl fun i _ => ?_)
    unfold F
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  simp_rw [he]
  rw [integral_finsetSum]
  · simp [ht]
  intro i _
  exact ((L i).continuous.comp ((b i).val.continuous.smul a.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Reproduces

end
end PolarHeat.Round.Harmonics
