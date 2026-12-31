/-
The two trace identities give the linear and trace-free quadratic multiplicities in all dimensions.
-/
import PolarHeat.RoundProjectionTrace

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

theorem first_rank : (finrank ℝ (oneSpace V) : ℝ) = dimR V := by
  have he (x : S V) : first x x = dimR V := by
    rw [first,ContinuousMap.smul_apply,smul_eq_mul,Xc_apply,real_inner_self_eq_norm_sq,
      unit,one_pow,mul_one]
  rw [← (first_projection (V:=V)).trace]
  simp [he]

theorem second_rank : (finrank ℝ (twoSpace V) : ℝ) = (dimR V - 1)*(dimR V + 2)/2 := by
  have he (x : S V) : second x x = (dimR V - 1)*(dimR V + 2)/2 := by
    rw [second,ContinuousMap.smul_apply,smul_eq_mul,Qc_apply,real_inner_self_eq_norm_sq,unit]
    ring
  rw [← (second_projection (V:=V)).trace]
  simp [he]

end
end PolarHeat.Round.Harmonics
