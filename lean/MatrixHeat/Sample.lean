/-
The linear functional given by the spectral density on the
determinant-one torus. It acts by real multipliers on the modes.
-/
import MatrixHeat.Flow

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

def rho (b : Fin n) (t : ℝ) (u : Vec n) : ℝ :=
  density t (groupPoint b u) * ‖delta u‖^2

theorem rho_cont (b : Fin n) (ht : 0 < t) : Continuous (rho b t) :=
  ((density_cont (by have := b.isLt; omega) ht).comp (groupPoint_cont b)).mul
    ((alternant_cont (staircase n)).norm.pow 2)

def sample (b : Fin n) (t : ℝ) (G : Mat n → ℂ) : ℂ :=
  (∫ x, (rho b t (chart b x):ℂ) * G (point (chart b x)) ∂cube n) / (n.factorial:ℂ)

theorem chart_rho (b : Fin n) (t : ℝ) (x : Vec n) : rho b t (chart b x) =
    density t (groupPoint b x) * ‖delta (chart b x)‖^2 := by
  have he : groupPoint b (chart b x) = groupPoint b x := by
    apply Subtype.ext
    change point (chart b (chart b x)) = point (chart b x)
    rw [chart_fixed b (chart_sum b x)]
  rw [rho,he]

theorem weight_real (p : Fin n → ℤ) (t : ℝ) : conj (weight t p) = weight t p := by
  rw [weight,map_mul,Complex.conj_ofReal,dimension,vandermonde_product]
  simp

theorem sample_mode (hn : 0 < n) (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) :
    sample b t (chi hn p) = weight t p := by
  rw [← weight_real p t,← moment_eq b ht,moment,map_div₀,map_natCast,
    ← integral_conj,sample]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [paired,chart_rho,chi_point hn (chart_sum b x)]
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply,Complex.ofReal_mul]
  ring

theorem sample_add (b : Fin n) (ht : 0 < t) {G H : Mat n → ℂ}
    (hg : Continuous G) (hh : Continuous H) :
    sample b t (fun M => G M + H M) = sample b t G + sample b t H := by
  have hu := Complex.continuous_ofReal.comp ((rho_cont b ht).comp (chart_cont b))
  have hv := point_cont.comp (chart_cont b)
  unfold sample
  simp_rw [mul_add]
  rw [integral_add,add_div]
  · exact cube_int (hu.mul (hg.comp hv))
  · exact cube_int (hu.mul (hh.comp hv))

theorem sample_mul (b : Fin n) (t : ℝ) (c : ℂ) (G : Mat n → ℂ) :
    sample b t (fun M => c * G M) = c * sample b t G := by
  unfold sample
  simp_rw [mul_left_comm _ c, integral_const_mul,mul_div_assoc]

end
end HeatKernel.FirstFoot.MatrixHeat
