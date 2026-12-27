/-
The convolution square takes its maximum at the identity.
This follows from translation invariance and a square inequality.
-/
import MatrixHeat.Strict

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem haar_amgm (hn : 0 < n) (g : SU n) {f : SU n → ℝ} (hf : Continuous f) :
    (∫ x, f x * f (g*x) ∂haar hn) ≤ ∫ x, f x * f x ∂haar hn := by
  have hc : Continuous (fun x => f (g*x)) := hf.comp (continuous_const.mul continuous_id)
  have hi : Integrable (fun x => f x * f x) (haar hn) := haar_integrable hn (hf.mul hf)
  have hj : Integrable (fun x => f (g*x) * f (g*x)) (haar hn) := haar_integrable hn (hc.mul hc)
  have hk : Integrable (fun x => f x * f (g*x)) (haar hn) := haar_integrable hn (hf.mul hc)
  have he : (∫ x, f x * f (g*x) + f x * f (g*x) ∂haar hn) ≤
      ∫ x, f x * f x + f (g*x) * f (g*x) ∂haar hn := by
    refine integral_mono (hk.add hk) (hi.add hj) ?_
    intro x
    nlinarith [sq_nonneg (f x - f (g*x))]
  rw [integral_add hk hk,integral_add hi hj,integral_mul_left_eq_self (fun x => f x * f x)] at he
  linarith

theorem at_identity (hn : 0 < n) (ht : 0 < t) (g : SU n) :
    density t g ≤ density t (1 : SU n) := by
  have hs := half_pos ht
  have he := product hn hs hs g
  have hf := product hn hs hs 1
  simp only [add_halves,one_mul] at he hf
  rw [← he,← hf]
  exact haar_amgm hn g (density_cont hn hs)

end
end HeatKernel.FirstFoot.MatrixHeat
