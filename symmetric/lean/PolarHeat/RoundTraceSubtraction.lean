/-
Removing the trace from a rank-one quadratic yields the normalized zonal pairing.
-/
import PolarHeat.RoundFourthMoment

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

def Qc (x : V) : C(S V,ℝ) := dimR V • Xc x ^ 2 - ‖x‖^2 • (1 : C(S V,ℝ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
@[simp] theorem Qc_apply (x : V) (y : S V) :
    Qc x y = dimR V * ⟪x,y.val⟫ ^ 2 - ‖x‖^2 := by simp [Qc]

theorem centered (x : V) : mean (Qc x) = 0 := by
  rw [Qc,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    mean_one,mul_one,mean_square,sub_self]

theorem mixed_square (x y : V) :
    dimR V * (dimR V + 2) * mean (Xc x^2 * Xc y^2) =
      ‖x‖^2 * ‖y‖^2 + 2*⟪x,y⟫^2 := by
  have hu := congrArg ((dimR V * (dimR V + 2)) * ·) (fourth x y)
  have hv := congrArg ((‖x‖^2 * ‖y‖^2 + 2*⟪x,y⟫^2) * ·) (trace_fourth (V:=V))
  linarith only [hu,hv]

theorem mean_quadratic (x y : V) :
    (dimR V + 2)/2 * mean (Qc x * Qc y) =
      dimR V * ⟪x,y⟫^2 - ‖x‖^2 * ‖y‖^2 := by
  rw [Qc,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,map_sub,map_smul,map_smul,
    centered,smul_zero,sub_zero,smul_eq_mul]
  rw [Qc,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (dimR V * ·) (mixed_square x y),
    congrArg (((dimR V + 2) * ‖y‖^2) * ·) (mean_square x)]

end
end PolarHeat.Round.Harmonics
