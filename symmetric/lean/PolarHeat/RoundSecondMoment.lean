/-
Second moments of all linear spherical harmonics by polarization.
-/
import PolarHeat.RoundCoordinateLaw

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

theorem mean_square (x : V) : dimR V * mean (Xc x ^ 2) = ‖x‖^2 := by
  have he := congrArg mean (norm_sum (V:=V))
  rw [mean_one,map_sum] at he
  simp_rw [fun i => pure (stdOrthonormalBasis ℝ V i) 2,OrthonormalBasis.norm_eq_one,
    one_pow,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [pure x]
  change dimR V * mean (Xc (pole V) ^ 2) = 1 at he
  rw [mul_left_comm,he,mul_one]

theorem mean_pair (x y : V) : dimR V * mean (Xc x * Xc y) = ⟪x,y⟫ := by
  have he : Xc (x+y) ^ 2 - Xc (x-y)^2 = (4:ℝ) • (Xc x * Xc y) := by
    rw [map_add,map_sub]
    ext1 z
    simp
    ring
  have hm := congrArg mean he
  rw [map_sub,map_smul,smul_eq_mul] at hm
  have a := mean_square (x+y)
  have b := mean_square (x-y)
  rw [norm_add_sq_real] at a
  rw [norm_sub_sq_real] at b
  linarith only [a,b,congrArg (dimR V * ·) hm]

end
end PolarHeat.Round.Harmonics
