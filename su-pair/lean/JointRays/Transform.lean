/-
Exact integral of the pure exponential used for comparison at
negative Mellin orders. The substitution y = 1/t reduces it to
the ordinary positive Gamma integral.
-/
import JointRays.RealOrder

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {p : ℝ}

def inverseTime (p b t : ℝ) := t^(-p-1) * damp b t

theorem transform (hp : 0 < p) (hb : 0 < b) :
    (∫ t, inverseTime p b t ∂rayVolume) = (1/b)^p * Gamma p := by
  rw [rayVolume,← Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb,
    ← integral_comp_rpow_Ioi (fun y : ℝ => y^(p-1) * exp (-(b*y))) (show (-1:ℝ) ≠ 0 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := Set.mem_Ioi.mp ht
  dsimp only [inverseTime,damp]
  rw [smul_eq_mul,abs_neg,abs_one,one_mul,← rpow_mul ht'.le,
    ← mul_assoc,← rpow_add ht',rpow_neg_one,neg_div,div_eq_mul_inv]
  rw [show (-1:ℝ)-1 + -1*(p-1) = -p-1 by ring]

theorem inverse_int (hp : 0 < p) (hb : 0 < b) : Integrable (inverseTime p b) rayVolume := by
  by_contra h
  have he := (integral_undef h).symm.trans
    (transform hp hb)
  exact (mul_pos (rpow_pos_of_pos (one_div_pos.mpr hb) p) (Gamma_pos_of_pos hp)).ne he

theorem weighted_formula (hp : 0 < p) (hb : 0 < b) (C : ℝ) :
    (∫ t, C*inverseTime p b t ∂rayVolume) = C * ((1/b)^p * Gamma p) := by
  rw [integral_const_mul,transform hp hb]

end
end HeatKernel.FirstFoot.JointRays
