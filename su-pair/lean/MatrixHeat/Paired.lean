/-
Pair a trace tilt with its opposite after translation. The product
of the two tests is independent of the integration variable.
-/
import MatrixHeat.Exponential
import MatrixHeat.AtIdentity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric Matrix

variable {n : ℕ} {u : Vec n} {t : ℝ}

def partner (A : Mat n) (g : SU n) := -(A*g.val)

def shiftValue (A : Mat n) (g : SU n) := (proj A g.val - proj A 1) / 2

theorem partner_growth (A : Mat n) (g : SU n) : growth (partner A g) = growth A := by
  have hu : g.val ∈ unitary (Mat n) := (mem_specialUnitaryGroup_iff.mp g.property).1
  rw [growth,growth,partner,← neg_one_smul ℝ,speed_scale,speed_right hu,neg_sq,
    one_pow,one_mul]

theorem paired_value (A : Mat n) (g x : SU n) :
    tiltTest A (g*x) * tiltTest (partner A g) x = exp (shiftValue A g)^2 := by
  have he : (g*x).val = g.val*x.val := rfl
  rw [tiltTest,tilt,tiltTest,tilt,shiftValue,sq,← exp_add,← exp_add,he]
  congr 1
  simp only [partner,proj,neg_mul,mul_one,mul_assoc,trace_neg,Complex.neg_re]
  ring

theorem paired_sum (A : Mat n) (g x : SU n) :
    2 * exp (shiftValue A g) ≤ tiltTest A (g*x) + tiltTest (partner A g) x := by
  have hh := paired_value A g x
  have hp := tilt_pos A (g*x)
  have hq := tilt_pos (partner A g) x
  nlinarith [sq_nonneg (tiltTest A (g*x) - tiltTest (partner A g) x)]

theorem paired_bound (hn : 0 < n) (ht : 0 < t) (A : Mat n) (g x : SU n) :
    2 * exp (shiftValue A g) * (density t x * density t (g*x)) ≤
      density t (1 : SU n) *
        (density t (g*x) * tiltTest A (g*x) + density t x * tiltTest (partner A g) x) := by
  have ha := density_nonneg hn ht x
  have hb := density_nonneg hn ht (g*x)
  refine (mul_le_mul_of_nonneg_right (paired_sum A g x) (mul_nonneg ha hb)).trans ?_
  rw [add_mul,mul_add]
  apply add_le_add
  · convert mul_le_mul_of_nonneg_right (at_identity hn ht x)
      (mul_nonneg hb (tilt_pos A (g*x)).le) using 1
    ring
  · convert mul_le_mul_of_nonneg_right (at_identity hn ht (g*x))
      (mul_nonneg ha (tilt_pos (partner A g) x).le) using 1
    ring

end
end HeatKernel.FirstFoot.MatrixHeat
