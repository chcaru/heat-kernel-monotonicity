/-
Elementary bounds at short times.
-/
import FirstFoot.CoolForce

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {t : ℝ}

theorem factor_small (hn : 0 < n) (ht : 0 < t) : factor n t ≤ t^4 := by
  have hq : 1 ≤ q n := one_le_sqrt.mpr (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have he : exp (-(ct t/2)) ≤ t := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (ct t/2)) ht.le
    linarith only [ha,ct_lower ht,ht]
  have h := pow_le_pow_left₀ (exp_pos _).le he 4
  rw [← exp_nat_mul] at h
  refine le_trans ?_ h
  rw [factor,exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hq (ct_pos ht).le]

theorem model_small (hn : 0 < n) (ht : 0 < t) : model n t ≤ t^5 := by
  rw [pow_succ',model]
  exact mul_le_mul_of_nonneg_left (factor_small hn ht) ht.le

theorem sinh_lower (ht : 0 < t) : t ≤ sinh t := by
  obtain ⟨x,_,he⟩ := exists_hasDerivAt_eq_slope sinh cosh ht
    (continuous_sinh.continuousOn) (fun u _ => hasDerivAt_sinh u)
  rw [sinh_zero,sub_zero,sub_zero] at he
  have hh := one_le_cosh x
  rwa [he,le_div_iff₀ ht,one_mul] at hh

theorem force_small (ht : 0 < t) (hl : t ≤ 1) : force t ≤ 8*cosh 1/t^3 := by
  have hc : cosh (t/2) ≤ cosh 1 := by
    rw [cosh_le_cosh,abs_of_pos (half_pos ht),abs_one]
    linarith
  calc
    _ ≤ cosh 1 / (t/2)^3 :=
      div_le_div₀ (cosh_pos _).le hc (by positivity)
        (pow_le_pow_left₀ (half_pos ht).le (sinh_lower (half_pos ht)) _)
    _ = _ := by field_simp; ring

def constant (n : ℕ) := 8*cosh 1*(n:ℝ)^4

theorem constant_pos (hn : 0 < n) : 0 < constant n := by unfold constant; positivity

theorem short_force {X F : ℤ → ℝ} (h : Row n t X F) (hl : t ≤ 1)
    (hs : Separated X (t/n)) {i : ℕ} (hi : i ∈ range n) :
    |F i| ≤ constant n / t^3 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le hn
  have ht := h.time
  have hp : 0 < t/n := by positivity
  have hu := force_small hp ((div_le_self ht.le hn).trans hl)
  refine (h.abs_force hp hs hi).trans ((mul_le_mul_of_nonneg_left hu hn'.le).trans_eq ?_)
  unfold constant
  field_simp

end Cooling

end
end HeatKernel.FirstFoot
