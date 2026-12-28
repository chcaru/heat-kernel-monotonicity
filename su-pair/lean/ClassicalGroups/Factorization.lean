/-
A product on the punctured plane for the discrete Gaussian determinant. Limits are unconditional over all finite sets.
-/
import ClassicalGroups.Truncated
import Mathlib.Analysis.Normed.Ring.InfiniteProd

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

theorem one_multipliable (R : Row n T) (w : ℂ) :
    Multipliable (fun j => oneBit w (R.α j)) := by
  let f := fun i => ((R.α i:ℂ) * (w-1))/(1+R.α i)
  have h : Summable (fun j => ‖f j‖) := by
    refine (R.alpha_sum.mul_right ‖w-1‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    have hp := (R.alpha_range j).1
    have hn : ‖(1:ℂ) + R.α j‖ = 1 + R.α j := by
      simpa using Complex.norm_of_nonneg (show 0 ≤ 1 + R.α j by positivity)
    rw [show f j = _ from rfl,norm_div,norm_mul,Complex.norm_of_nonneg hp.le,hn]
    exact div_le_self (by positivity) (by linarith)
  refine (multipliable_one_add_of_summable h).congr fun j => ?_
  have hn : (1:ℂ) + R.α j ≠ 0 := by
    have hp := (R.alpha_range j).1
    exact_mod_cast (show (1:ℝ)+R.α j ≠ 0 by positivity)
  unfold f oneBit
  field_simp
  ring

theorem two_multipliable (R : Row n T) (w : ℂ) :
    Multipliable (fun j => twoBits w (R.α j)) :=
  ((one_multipliable R w).mul (one_multipliable R w⁻¹)).congr fun j =>
    by rw [oneBit,oneBit,twoBits,div_mul_div_comm,sq]

theorem law_product (R : Row n T) {w : ℂ} (hw : w ≠ 0) :
    HasProd (fun j => twoBits w (R.α j)) (lawFunction R.law w) := by
  rw [(two_multipliable R w).hasProd_iff_tendsto_nat]
  have h := value_limit (R.tails.active 0).conv (law_rapid R.tails 0) (Complex.log w)
  change Tendsto (fun k => value (RayCount.trunc R.labels 0 k) (Complex.log w)) atTop
    (𝓝 (canon R.tails 0 (Complex.log w))) at h
  simpa only [finite_product,← law_exp,Complex.exp_log hw,Row.law] using h

theorem product_formula (R : Row n T) (ht : 0 < t) (e : π^2/t = T)
    {w : ℂ} (hw : w ≠ 0) :
    HasProd (fun j => twoBits w (R.α j)) (G n t w / G n t 1) := by
  rw [R.multiplicative ht e hw,mul_div_cancel_right₀ _ (R.unit_ne ht e)]
  exact law_product R hw

theorem zeros_and_product (hn : 0 < n) (ht : 0 < t) :
    (∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (G n t) w ∧
      (G n t w = 0 → deriv (G n t) w ≠ 0 ∧ w.im = 0 ∧ w.re < 0)) ∧
    Nat.card {w : ℂ // factor t < ‖w‖ ∧ ‖w‖ < 1 ∧ G n t w = 0} = n ∧
    ∃ α : ℕ → ℝ, Summable α ∧ (∀ j, α j ∈ Set.Ioo (0:ℝ) 1) ∧
      ∀ w : ℂ, w ≠ 0 → HasProd (fun j => twoBits w (α j)) (G n t w / G n t 1) := by
  obtain ⟨R⟩ := exists_row hn (show 0 < π^2/t by positivity)
  refine ⟨fun w hw => ⟨R.regular ht rfl hw,fun hz => ⟨R.simple ht rfl hw hz,?_⟩⟩,
    R.count ht rfl,R.α,R.alpha_sum,R.alpha_range,fun w hw => product_formula R ht rfl hw⟩
  obtain ⟨i,rfl⟩ := (R.zeros ht rfl hw).mp hz
  simp only [Row.zeroAt,Complex.neg_im,Complex.ofReal_im,neg_zero,Complex.neg_re,
    Complex.ofReal_re,neg_lt_zero,exp_pos,and_self]
end
end HeatKernel.FirstFoot.Winding
