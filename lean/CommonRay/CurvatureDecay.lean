/-
A pointwise absolute bound on the second derivative with the square
root of the heat kernel as an off-diagonal factor.
-/
import CommonRay.Overlap

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {X : Mat n} {s t r : ℝ}

theorem haar_square (hn : 0 < n) {f : SU n → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂haar hn)^2 ≤ ∫ x, f x ^ 2 ∂haar hn := by
  let c := ∫ x, f x ∂haar hn
  have hi := (haar_integrable hn hf).const_mul (2*c)
  have hj : Integrable (fun x => f x^2) (haar hn) := haar_integrable hn (hf.pow 2)
  have he : (∫ x, 2*c*f x ∂haar hn) ≤ ∫ x, f x ^ 2 + c^2 ∂haar hn := by
    refine integral_mono hi (hj.add (integrable_const _)) ?_
    intro x
    change 2*c*f x ≤ f x^2 + c^2
    nlinarith [sq_nonneg (f x-c)]
  rw [integral_const_mul,integral_add hj (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  change 2 * c * c ≤ (∫ x, f x ^ 2 ∂haar hn) + c^2 at he
  change c^2 ≤ _
  linarith

theorem cost_nonnegative (hX : Tangent X) : 0 ≤ cost X :=
  (speedSq_nonneg X).trans_eq (MetricHeat.pairing_self hX).symm

theorem curvature_sq (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) :
    bending hn X (t+t) g ^ 2 ≤
      (4 * cost X * (density (t/2) (1:SU n) / t)) ^ 2 * density (t+t) g := by
  let A := 4 * cost X * (density (t/2) (1:SU n) / t)
  have huv := speed_cont hn ht X
  have hu := density_cont hn ht
  have hm : Continuous (fun x => g*x) := continuous_const.mul continuous_id
  have hf := huv.mul (huv.comp hm)
  have he := haar_square hn hf
  have hj : A^2 * density (t+t) g =
      (∫ x, A^2 * (density t x * density t (g*x)) ∂haar hn) := by
    rw [integral_const_mul,MatrixHeat.product hn ht ht]
  change (∫ x, velocity hn X t x * velocity hn X t (g*x) ∂haar hn)^2 ≤ _ at he
  rw [shifted_second hn ht hX g,neg_sq] at he
  rw [hj]
  refine he.trans (integral_mono (haar_integrable hn (hf.pow 2))
    ((haar_integrable hn (hu.mul (hu.comp hm))).const_mul _) ?_)
  intro x
  change (velocity hn X t x * velocity hn X t (g*x))^2 ≤ A^2 * (density t x * density t (g*x))
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (cost_nonnegative hX))
    (div_nonneg (density_nonneg hn (half_pos ht) _) ht.le)
  rw [mul_pow]
  exact (mul_le_mul (gradient hn ht hX x) (gradient hn ht hX (g*x)) (sq_nonneg _)
    (mul_nonneg ha (density_nonneg hn ht x))).trans_eq (by unfold A; ring)

theorem curvature (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) :
    |bending hn X t g| ≤
      8 * cost X * (density (t/4) (1:SU n) / t) * √(density t g) := by
  have he := curvature_sq hn (half_pos ht) hX g
  rw [add_halves,show t/2/2 = t/4 by ring,
    show 4 * cost X * (density (t/4) (1:SU n) / (t/2)) =
      8 * cost X * (density (t/4) (1:SU n) / t) by ring] at he
  have hh : 0 ≤ 8 * cost X * (density (t/4) (1:SU n) / t) :=
    mul_nonneg (mul_nonneg (by norm_num) (cost_nonnegative hX))
      (div_nonneg (density_nonneg hn (by positivity) _) ht.le)
  have hu := Real.abs_le_sqrt he
  rwa [sqrt_mul (sq_nonneg _),Real.sqrt_sq hh] at hu

end
end HeatKernel.FirstFoot.CommonRay
