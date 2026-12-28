/-
An explicit positive endpoint derivative at a fixed shortest logarithm in every degree at least four.
-/
import ClassicalGroups.LongRay

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

def witness (n : ℕ) : Vec (n+4) :=
  Fin.cons (2/(2*π)) (Fin.cons (2/(2*π))
    (Fin.cons ((2*π-6)/(2*π)) (Fin.cons ((2-2*π)/(2*π)) (0:Vec n))))

theorem zero (n : ℕ) : ∑ i, witness n i = 0 := by
  simp [witness,Fin.sum_univ_succ]
  ring

theorem narrow (n : ℕ) : Width (witness n) := by
  refine ⟨2/(2*π)-1/2,?_⟩
  have hp := pi_pos
  have h₁ : 0 ≤ (2*π-6)/(2*π) := by
    exact div_nonneg (by linarith [pi_gt_three]) (by positivity)
  have h₂ : (2*π-6)/(2*π) ≤ 2/(2*π) :=
    div_le_div_of_nonneg_right (by linarith [pi_lt_d2]) (by positivity)
  have h₃ : (2-2*π)/(2*π) = 2/(2*π)-1 := by field_simp
  have h₄ : 2/(2*π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [pi_gt_three])
  intro i
  cases i using Fin.cases with
  | zero => simp only [witness,Fin.cons_zero]; constructor <;> linarith
  | succ i =>
    cases i using Fin.cases with
    | zero => simp only [witness,Fin.cons_succ,Fin.cons_zero];constructor <;> linarith
    | succ i =>
      cases i using Fin.cases with
      | zero => simp only [witness,Fin.cons_succ,Fin.cons_zero];constructor <;> linarith
      | succ i =>
        cases i using Fin.cases <;> simp only [witness,Fin.cons_succ,Fin.cons_zero,
          Pi.zero_apply] <;> constructor <;> linarith

theorem sine_sign : 0 < sin 2+sin 6 := by
  have hc : cos 2 < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_lt_d2])
    (by linarith [pi_gt_three])
  have hs : sin 4 < 0 := by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_gt_three]) (by linarith [pi_lt_d2])
  rw [sin_add_sin,show ((2:ℝ)+6)/2 = 4 by norm_num,show ((2:ℝ)-6)/2 = -2 by norm_num,cos_neg]
  exact mul_pos_of_neg_of_neg (by linarith) hc

theorem rise_pos (n : ℕ) : 0 < rise (witness n) (witness n) := by
  have hp := pi_pos
  have hi (x : ℝ) : 2*π*(x/(2*π)) = x := by field_simp
  simp only [rise,witness,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,mul_zero,
    sum_const_zero,add_zero,hi,sin_sub_two_pi,show 2*π-6 = -(6-2*π) by ring,sin_neg]
  linarith only [mul_pos (show 0 < 2*π-6 by linarith [pi_gt_three]) sine_sign]


theorem fixed_witness (n : ℕ) :
    Shortest (generator (witness n)) ∧ Minimizing (generator (witness n)) ∧
      ∀ᶠ t : ℝ in atTop, 0 < radial t (zero n) := by
  have hh := narrow n
  obtain ⟨c,hc⟩ := hh
  refine ⟨log_bound (Radial.minimal_of_range (zero n) hc),minimizing (zero n) (narrow n),?_⟩
  obtain ⟨r,hr,h⟩ := radial_asymptotic (show 3 ≤ n+4 by omega)
  have hs := rise_pos n
  have hp : 0 < 2*↑(n+4:ℕ)*rise (witness n) (witness n) := by positivity
  filter_upwards [hr.eventually (gt_mem_nhds hp),eventually_ge_atTop (1:ℝ)] with t ht hu
  have he := (abs_le.mp (h t hu _ (zero n) (narrow n))).1
  have hv : 0 < exp (t*first (n+4))*radial t (zero n) := by linarith only [he,ht]
  exact pos_of_mul_pos_right hv (exp_pos _).le
end
end HeatKernel.FirstFoot.Spectral
