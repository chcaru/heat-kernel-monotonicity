/-
Fourth moments by polarizing a single zonal moment and taking one trace.
-/
import PolarHeat.RoundSecondMoment

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

theorem fourth (x y : V) :
    3 * mean (Xc x^2 * Xc y^2) =
      (‖x‖^2*‖y‖^2 + 2*⟪x,y⟫^2) * mean (Xc (pole V)^4) := by
  have he : Xc (x+y)^4 + Xc (x-y)^4 =
      (2:ℝ) • (Xc x^4 + Xc y^4) + (12:ℝ) • (Xc x^2 * Xc y^2) := by
    rw [map_add,map_sub]
    ext1 z
    simp
    ring
  have hm := congrArg mean he
  simp only [map_add,map_smul,smul_eq_mul] at hm
  rw [← map_add Xc,pure (x+y),pure (x-y),pure x,pure y,
    show ‖x+y‖^4 = (‖x+y‖^2)^2 by ring,
    show ‖x-y‖^4 = (‖x-y‖^2)^2 by ring,norm_add_sq_real,norm_sub_sq_real] at hm
  linarith only [hm]

theorem trace_fourth :
    dimR V * (dimR V + 2) * mean (Xc (pole V)^4) = 3 := by
  let b := stdOrthonormalBasis ℝ V
  let p := pole V
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i _ => fourth (b i) p)
  rw [← mul_sum,← map_sum,← sum_mul,norm_sum,one_mul,← sum_mul,sum_add_distrib,
    ← mul_sum,OrthonormalBasis.sum_sq_inner_right] at he
  simp only [OrthonormalBasis.norm_eq_one,p,norm_pole,one_pow,mul_one,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hu := mean_square (pole V)
  rw [norm_pole,one_pow] at hu
  unfold dimR at *
  linarith only [hu,congrArg ((finrank ℝ V : ℝ) * ·) he]

end
end PolarHeat.Round.Harmonics
