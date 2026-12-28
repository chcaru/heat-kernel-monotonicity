/-
Strict positivity of the fixed-degree constant β = −B′/B at D = 1/m.
-/
import ClassicalGroups.ColdIdentity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def beta (p : ℕ) := -deriv (basis p) (foot (p+1))/basis p (foot (p+1))

theorem cosine_bound (hm : 3 ≤ m) : 1-1/((m:ℝ)-1) ≤ cos (π*foot m) := by
  rcases eq_or_lt_of_le hm with he|hh
  · subst m
    norm_num [foot,mul_one_div,cos_pi_div_three]
  have h₁ : (4:ℝ) ≤ m := by exact_mod_cast hh
  have h₂ : 0 < (m:ℝ)-1 := by linarith
  refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := π*foot m))
  rw [sub_le_sub_iff_left,foot]
  have hk : π^2/2 < 16/3 := by nlinarith [pi_lt_d2,pi_pos]
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hk h₂]

theorem beta_bound (hm : 3 ≤ m) :
    (m:ℝ)-1-1/((m:ℝ)-1) < π*cos (π*foot m)/sin (π*foot m) := by
  have h₁ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : 0 < (m:ℝ)-1 := by linarith
  have hl := cosine_bound hm
  have hc : 0 < cos (π*foot m) := by
    linarith [show 1/((m:ℝ)-1) < 1 by rw [div_lt_one h₂];linarith]
  calc (m:ℝ)-1-1/((m:ℝ)-1)
    _ = m*(1-1/((m:ℝ)-1)) := by field_simp;ring
    _ ≤ m*cos (π*foot m) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ < _ := by
      rw [lt_div_iff₀ (foot_sine hm)]
      have hs := sin_lt (mul_pos pi_pos (foot_range hm).1)
      refine (mul_lt_mul_of_pos_left hs (by positivity : 0 < (m:ℝ)*cos _)).trans_eq ?_
      rw [foot]
      field_simp

theorem basis_diff (p : ℕ) (h : sin (π*D) ≠ 0) :
    AnalyticAt ℝ (basis p) D := by
  unfold basis
  fun_prop (disch := exact pow_ne_zero _ h)

theorem basis_pos (hp : 3 ≤ p+1) : 0 < basis p (foot (p+1)) := by
  have hs := foot_sine hp
  obtain ⟨hl,hu⟩ := foot_range hp
  have h : 0 < 1-foot (p+1) := by linarith
  unfold basis
  positivity


set_option maxHeartbeats 500000 in
theorem basis_slope (hp : 0 < p) (hx : 0 < D) (hu : D < 1) (hs : sin (π*D) ≠ 0) :
    deriv (basis p) D = basis p D * (p/D-1/(1-D)-(p+1:ℝ)*(π*cos (π*D)/sin (π*D))) := by
  have hd := ((hasDerivAt_id' D).fun_pow p).fun_mul ((hasDerivAt_id' D).const_sub 1)
  have ht := (((hasDerivAt_id' D).const_mul π).sin).fun_pow (p+1)
  have he : D^p = D^(p-1)*D := by rw [← pow_succ,Nat.sub_add_cancel hp]
  have hh : HasDerivAt (basis p) _ D := hd.div ht (pow_ne_zero _ hs)
  rw [hh.deriv,basis]
  simp only [mul_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have hy := sub_pos.mpr hu
  rw [he,pow_succ (sin (π*D))]
  rw [mul_comm π D] at hs
  field_simp
  ring

theorem beta_pos (hp : 3 ≤ p+1) : 0 < beta p := by
  obtain ⟨hl,hu⟩ := foot_range hp
  have hd := basis_slope (by omega : 0 < p) hl (by linarith) (foot_sine hp).ne'
  rw [beta,lt_div_iff₀ (basis_pos hp),zero_mul,neg_pos,hd]
  apply mul_neg_of_pos_of_neg (basis_pos hp)
  have he : (p:ℝ)/foot (p+1)-1/(1-foot (p+1)) =
      (p+1:ℝ)*((p+1:ℝ)-1-1/((p+1:ℝ)-1)) := by
    have hi : (0:ℝ) < p := Nat.cast_pos.mpr (by omega)
    rw [foot]
    push_cast
    field_simp
    ring_nf
    field_simp
  rw [he,sub_neg]
  have h := beta_bound hp
  rw [Nat.cast_add,Nat.cast_one] at h
  exact mul_lt_mul_of_pos_left h (by positivity)
end
end HeatKernel.FirstFoot.Cold
