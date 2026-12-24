/-
Differentiation in the endpoint, including arbitrary multiplicities.
-/
import FirstFoot.GaussColumn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {t R y x : ℝ} (σ k : ℕ)

theorem atom_turn (j : ℤ) (y t x : ℝ) :
    HasDerivAt (fun z => atom σ k j z t x)
      (act t x (fun i => atom σ i j y t x) k) y := by
  have hu := (hasDerivAt_id' y).const_add (j:ℝ)
  have hv := (((hu.pow 2).const_mul (-t)).fun_add (hu.mul_const x)).exp
  refine ((((hu.pow k).const_mul (wave σ j)).fun_mul hv)).congr_deriv ?_
  simp only [Pi.pow_apply,atom,act,pow_add]
  norm_num
  ring

def cover (k : ℕ) (t R x : ℝ) (j : ℤ) :=
  ‖(k:ℝ)‖ * envelope (k-1) t R j + ‖2*t‖ * envelope (k+1) t R j +
    ‖x‖ * envelope k t R j

theorem cover_sum (t R x : ℝ) : Summable (cover k t R x) :=
  (((envelope_sum _ _ _).mul_left _).add ((envelope_sum _ _ _).mul_left _)).add
    ((envelope_sum _ _ _).mul_left _)

theorem cover_le (ht : 0 < t) (hy : |y| ≤ R) (hx : |x| ≤ R) (j : ℤ) :
    ‖act t x (fun i => atom σ i j y t x) k‖ ≤ cover k t R x j := by
  have h (i : ℕ) (a : ℝ) : ‖a*atom σ i j y t x‖ ≤ ‖a‖ * envelope i t R j := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (estimate _ _ _ ht le_rfl hy hx) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _))) (h _ _))

theorem moment_turn (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun z => moment σ k z t x)
      (act t x (fun i => moment σ i y t x) k) y := by
  let R := |x|+|y|+1
  have hs : y ∈ Set.Ioo (-R) R := abs_lt.mp (by unfold R; linarith [abs_nonneg x])
  have hx : |x| ≤ R := by unfold R; linarith [abs_nonneg y]
  have hsum (i : ℕ) := (atom_sum σ i y x ht).hasSum
  exact (hasDerivAt_tsum_of_isPreconnected
    (g := fun j z => atom σ k j z t x)
    (g' := fun j z => act t x (fun i => atom σ i j z t x) k)
    (cover_sum k t R x) isOpen_Ioo isPreconnected_Ioo (fun j z _ => atom_turn _ _ j z t x)
    (fun j _ hz => cover_le _ _ ht (abs_lt.mpr hz).le hx j) hs
    (atom_sum σ k y x ht) hs).congr_deriv
      ((((hsum (k-1)).mul_left (k:ℝ)).sub ((hsum (k+1)).mul_left (2*t))).add
        ((hsum k).mul_left x)).tsum_eq

theorem column_turn (ht : 0 < t) (y x : ℝ) (r : ℕ) :
    HasDerivAt (fun z => column σ z t x r k) (column σ y t x (r+1) k) y := by
  induction r generalizing k with
  | zero => exact moment_turn σ k ht y x
  | succ r ih =>
    exact (((ih (k-1)).const_mul (k:ℝ)).fun_sub
      ((ih (k+1)).const_mul (2*t))).fun_add ((ih k).const_mul x)

end Gaussian

end
end HeatKernel.FirstFoot
