/-
Every pole has a negative definite full Hessian. In the triangular profile this provides the initial comparison in both directions.
-/
import ClassicalGroups.WeakSigns
import ClassicalGroups.Inserted
import ClassicalGroups.ScalarHessian

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open Transitions

theorem pole_deriv {n : ℕ} (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) :
    deriv (fun r => density r (scalar b 0)) t < 0 := by
  have he : (∑' m : Label n, Winding.tilted 1 t m.val) =
      -deriv (fun r => density r (scalar b 0)) t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,Complex.ofReal_neg,← Winding.spectrum_one b ht,Winding.spectrum]
    exact tsum_congr fun m => by simp [Winding.signal,Winding.character,Weyl.freq]
  rw [← neg_pos,← he]
  obtain ⟨m,hm,hc⟩ := first_label hn
  refine (Winding.tilted_sum b ht 1).tsum_pos (fun k => ?_) m ?_
  · by_cases h : Transitions.size k.val = 0
    · simp [Winding.tilted,Transitions.mass,h]
    rw [Winding.tilted,pow_one]
    exact mul_nonneg (energy_nonneg hn h) (mass_nonneg _ _)
  rw [Winding.tilted,hc,pow_one,Transitions.mass]
  exact mul_pos (first_pos hn) (div_pos (mul_pos (sq_pos_of_ne_zero hm) (exp_pos _)) (by positivity))

theorem pole_line (ht : 0 < t) (x y : ℝ) (h : 0 < x^2 + 3*y^2) :
    iteratedDeriv 2 (fun r : ℝ => heat t (r*x) (r*y)) 0 < 0 := by
  let X := generator (triple x y)
  let b := (0 : Fin 3)
  have hx : Geometric.Tangent X := ⟨skew _,traceless.mpr (triple_zero _ _)⟩
  have he : (fun r : ℝ => heat t (r*x) (r*y)) =
      fun r : ℝ => space (Fin.pos b) t (scalar b 0) (r • X) := by
    funext r
    rw [Winding.scalar_zero,space,show ((1:SU 3).val) = 1 by rfl,one_mul]
    rw [show NormedSpace.exp (r • X) = (triple_reduction.group (r*x) (r*y)).val by
      change NormedSpace.exp (r • generator (triple x y)) = point (triple (r*x) (r*y))
      rw [← generator_smul,exponential,triple_linear]]
    rw [MatrixHeat.field_value (Fin.pos b) ht,Complex.ofReal_re]
    rfl
  have hc : 0 < Geometric.pairing X X := by
    change 0 < cost (generator (triple x y))
    rw [square_cost,Fin.sum_univ_three,triple0,triple1,triple2]
    have hp : (2:ℝ)*π ≠ 0 := by positivity
    field_simp
    linarith
  rw [he,second_line (space_smooth _ ht _),scalar_hessian (by decide) b 0 ht hx]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (pole_deriv (by decide) _ ht) (by norm_num)) hc

theorem initial_second (ht : 0 < t) :
    dx (dx heat) t 0 0 < 0 ∧ dy (dy heat) t 0 0 < 0 := by
  constructor
  · simpa only [mul_one,mul_zero,iteratedDeriv_succ,iteratedDeriv_zero] using!
      pole_line ht 1 0 (by norm_num)
  · simpa only [mul_one,mul_zero,iteratedDeriv_succ,iteratedDeriv_zero] using!
      pole_line ht 0 1 (by norm_num)
end
end HeatKernel.FirstFoot.Triangle
