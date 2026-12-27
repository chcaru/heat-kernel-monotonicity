/-
The absolutely convergent centered heat integral with the Mellin
weight, including the Green integral at β = 1. This defines the
kernel away from the pole without invoking a spectral calculus.
-/
import CommonRay.Power

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β : ℝ}

def potential (β : ℝ) (g : SU n) :=
  (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * (density t g - 1)) / Gamma β

theorem potential_int (hn : 2 ≤ n) (hb : 0 < β) {g : SU n} (hg : g ≠ 1) :
    IntegrableOn (fun t => t ^ (β-1) * (density t g - 1)) (Set.Ioi (0:ℝ)) := by
  have hi := (centered hn (power_admissible hn hb) (power_integral hn hb) hg).1
  rw [powerLaw,integrable_withDensity_iff (power_measurable β) (power_finite β)] at hi
  refine hi.congr ?_
  filter_upwards [power_ae β] with t ht
  rw [ht,mul_comm]

theorem potential_eq (hn : 2 ≤ n) (hb : 0 < β) {g : SU n} (hg : g ≠ 1) :
    potential β g = (Gamma β)⁻¹ * mixture (powerLaw β) g -
      (Gamma β)⁻¹ * (∫ t, 1 - offset 1 t ∂powerLaw β) := by
  have he : (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * (density t g - 1)) =
      ∫ t, density t g - 1 ∂powerLaw β := by
    rw [powerLaw,integral_withDensity_eq_integral_toReal_smul (power_measurable β)
      (power_finite β)]
    apply integral_congr_ae
    filter_upwards [power_ae β] with t ht
    rw [ht,smul_eq_mul]
  rw [potential,he,(centered hn (power_admissible hn hb) (power_integral hn hb) hg).2,
    div_eq_inv_mul,mul_sub]

theorem fractional (hn : 4 ≤ n) (h : Axes B) (hb : 0 < β) :
    Increases h (potential β) := by
  have hp : 2 ≤ n := by omega
  refine (positive hn h (power_admissible hp hb)).affine
    (c := -((Gamma β)⁻¹ * ∫ t, 1 - offset 1 t ∂powerLaw β))
    (inv_pos.mpr (Gamma_pos_of_pos hb)) ?_
  exact fun _ hg => (potential_eq hp hb hg).trans (sub_eq_add_neg _ _)

theorem green_integral (hn : 4 ≤ n) (h : Axes B) :
    (∀ g : SU n, g ≠ 1 → IntegrableOn (fun t => density t g - 1) (Set.Ioi (0:ℝ))) ∧
    Increases h (fun g : SU n => ∫ t in Set.Ioi (0:ℝ), density t g - 1) := by
  constructor
  · intro g hg
    simpa using potential_int (show 2 ≤ n by omega) zero_lt_one hg
  have he : potential 1 = fun g : SU n => ∫ t in Set.Ioi (0:ℝ), density t g - 1 := by
    funext g
    simp [potential,Gamma_one]
  rw [← he]
  exact fractional hn h zero_lt_one

end
end HeatKernel.FirstFoot.CommonRay
