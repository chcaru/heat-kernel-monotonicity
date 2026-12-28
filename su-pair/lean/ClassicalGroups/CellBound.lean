/-
Absolute convergence of the shifted lattice series, including insertions of the centered Casimir.
-/
import ClassicalGroups.TranslateCells

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

open Weyl

theorem casimir_lower (hn : 0 < n) {m : Fin n → ℤ} (hm : Transitions.size m ≠ 0) :
    0 ≤ casimir m := by
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl|h
  · rcases spectral_gap (by decide) hm with e|e|⟨e,_⟩ <;> norm_num [Transitions.first] at e ⊢ <;> linarith
  exact energy_nonneg h hm

theorem tilted_sum (b : Fin n) (ht : 0 < t) (p : ℕ) :
    Summable (fun m : Label n => tilted p t m.val) := by
  have hs : 0 < t/2 := by positivity
  refine ((mass_sum b hs).mul_left ((p.factorial:ℝ)/(t/2)^p)).of_norm_bounded fun m => ?_
  by_cases h : Transitions.size m.val = 0
  · simp [tilted,Transitions.mass,h]
  have hc := casimir_lower (Fin.pos b) h
  have hp := pow_div_factorial_le_exp ((t/2)*casimir m.val) (by positivity) p
  rw [mul_pow] at hp
  have he : casimir m.val^p * exp (-t*casimir m.val) ≤
      ((p.factorial:ℝ)/(t/2)^p) * exp (-(t/2)*casimir m.val) := by
    rw [show -(t/2)*casimir m.val = (t/2)*casimir m.val + (-t)*casimir m.val by ring,
      exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    field_simp at hp ⊢
    linarith
  rw [Real.norm_eq_abs,tilted,abs_of_nonneg (mul_nonneg (pow_nonneg hc _) (mass_nonneg _ _))]
  unfold Transitions.mass
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    rw [mul_left_comm,mul_left_comm _ (Transitions.size m.val ^ 2)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity)

def shell (n : ℕ) (t : ℝ) (z : ℂ) (k : ℤ) := ∑ i : Fin n,
  ‖displaced (n*t) (z + ((i.val:ℝ) / n - ((n:ℝ)-1)/2:ℝ)) k‖

theorem shell_sum (hn : 0 < n) (ht : 0 < t) (z : ℂ) : Summable (shell n t z) := by
  unfold shell
  exact summable_sum fun i _ => (displaced_sum (by positivity) _).norm

theorem shell_bound (t : ℝ) (z : ℂ) (m : Label n) (k : ℤ) :
    ‖displaced (n*t) (z + offset m.val) k‖ ≤ shell n t z k := by
  let i : Fin n := ⟨(∑ i, m.val i).toNat,
    by have := m.property; omega⟩
  have hi : (i.val:ℝ) = (((∑ j, m.val j):ℤ):ℝ) := by
    rw [show (i.val:ℝ) = ((i.val:ℤ):ℝ) by simp,show (i.val:ℤ) = _ from
      Int.toNat_of_nonneg m.property.1]
  rw [offset,← hi,shell]
  exact single_le_sum (f := fun i : Fin n =>
    ‖displaced (n*t) (z + ((i.val:ℝ) / n - ((n:ℝ)-1)/2:ℝ)) k‖)
    (fun _ _ => norm_nonneg _) (mem_univ i)

theorem displaced_all (b : Fin n) (ht : 0 < t) (z : ℂ) (p : ℕ) :
    Summable (fun k : Label n × ℤ => gaussian p t z (unpack k)) := by
  have h := (tilted_sum b ht p).norm.mul_of_nonneg (shell_sum (Fin.pos b) ht z)
    (fun _ => norm_nonneg _) (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
  refine h.of_norm_bounded fun k => ?_
  rw [Winding.split (Fin.pos b),norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (shell_bound _ _ _ _) (norm_nonneg _)

theorem gaussian_sum (hn : 0 < n) (ht : 0 < t) (z : ℂ) (p : ℕ) :
    Summable (gaussian (n := n) p t z) :=
  (Equiv.ofBijective _ (cells hn)).summable_iff.mp (displaced_all ⟨0,hn⟩ ht z p)
end
end HeatKernel.FirstFoot.Winding
