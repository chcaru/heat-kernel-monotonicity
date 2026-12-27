/-
Exact measure class for absolute convergence at every point off the
pole. The only restrictions are the first spectral moment at infinity
and finite inverse-time Laplace transforms at all positive arguments.
-/
import CommonRay.NearZero
import CommonRay.FarTest

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {ν : Measure ℝ}

def OffPoleIntegral (n : ℕ) (ν : Measure ℝ) :=
  ∀ g : SU n, g ≠ 1 → Integrable (fun t => density t g - offset 1 t) ν

theorem maximal (hn : 4 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    OffPoleIntegral n ν ↔ Admissible n ν := by
  refine ⟨fun hi => ⟨hne,hp,fun b hb => ?_⟩,fun hν _ hg => mixture_integrable (by omega) hν hg⟩
  obtain ⟨g,hg,A,hA,hsmall⟩ := near_zero_test hn hb
  obtain ⟨x,y,hx,hy,C,hC,hlarge⟩ := far_test hn
  have hj := ((hi g hg).norm.const_mul A).fun_add
    (((hi y hy).sub (hi x hx)).norm.const_mul C)
  refine hj.mono' (envelope_measurable _ _).aestronglyMeasurable ?_
  filter_upwards [hp] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (envelope_pos _ _ _),envelope]
  split
  · rename_i h1
    refine le_add_of_nonneg_of_le (mul_nonneg hA (norm_nonneg _)) ((hlarge t h1).trans ?_)
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_cancel_right,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hC.le
  rename_i h1
  refine le_add_of_le_of_nonneg ((hsmall t ⟨ht,lt_of_not_ge h1⟩).trans ?_)
    (mul_nonneg hC.le (norm_nonneg _))
  rw [offset,if_neg h1,sub_zero,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hA

end
end HeatKernel.FirstFoot.CommonRay
