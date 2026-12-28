/-
Reverse the separated Taylor coefficient and compare to an exponential.
-/
import ClassicalGroups.ShiftedGround

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


variable {p : ℕ}

theorem reversal_B (hp : m < p) (ht : 0 < T) :
    (p.factorial:ℂ)/(-2*(T:ℂ))^p * B p m 1 (T:ℂ) =
      model p m (argument p T) := by
  rw [B,model,← sum_subset (s₁ := range (m+1)) (range_mono (by omega : m+1 ≤ p+1))
    (fun i _ hi => by simp [Nat.choose_eq_zero_of_lt (show m < i by simp at hi;omega)]),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ p := by simp at hj;omega
  rw [model_entry (by omega),← Nat.factorial_mul_descFactorial h]
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have he : (-2*(T:ℂ))^p = (-2*T)^(p-j) * (-2*(T:ℂ))^j := by
    rw [← pow_add,Nat.sub_add_cancel h]
  have hf : ((p-j).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hz : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [one_pow,mul_one,he]
  field_simp

def core (m : ℕ) (T : ℝ) (p : ℕ) :=
  p.factorial / (-2*T)^p * (exp T * total m T p)

theorem core_bound (w : Window (m+1) T) (hp : m < p) (hq : p ≤ 2*(m+1)) :
    ‖↑(core m T p) - model p m (argument p T)‖ ≤ exp (-T/4) := by
  rw [← reversal_B hp w.pos,core]
  have he : (↑(B p m (1:ℝ) T):ℂ) = B p m 1 (T:ℂ) := by simp [B]
  have hf : ‖(p.factorial:ℂ)/(-2*(T:ℂ))^p‖ ≤ 1 := by
    have ht := w.pos
    rw [norm_div,Complex.norm_natCast,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_one (by positivity)]
    have hh : (p:ℝ) ≤ 2*↑(m+1:ℕ) := by exact_mod_cast hq
    refine le_trans (show (p.factorial:ℝ) ≤ (p:ℝ)^p by
      exact_mod_cast Nat.factorial_le_pow _) (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith [w.rank]
  rw [← he, Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,← mul_sub,norm_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans (difference w hp hq)


theorem core_asymptotic (h : Peak (m+1) T) (hp : m < p) (hq : p ≤ 2*(m+1)) :
    |exp ((p:ℝ)^2/(-2*T)) - core m T p| ≤
      ((p:ℝ)-m+1)/p * 16 * exp 64 + exp (-T/4) := by
  have ht := h.pos
  have hx : ‖argument p T‖ ≤ 16 := by
    rw [arg_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ (by positivity)]
    have hh : (p:ℝ) ≤ 2*↑(m+1:ℕ) := by exact_mod_cast hq
    nlinarith [h.low]
  have he : argument p T = ↑((p:ℝ)^2/(-2*T):ℝ) := by unfold argument;push_cast;rfl
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_exp,← he]
  have hc := core_bound h.plateau.toWindow hp hq
  rw [norm_sub_rev] at hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hc)
  refine (model_error (by omega) hp.le hx).trans ?_
  have h' : (m:ℝ) < p := by exact_mod_cast hp
  gcongr
end
end HeatKernel.FirstFoot.EdgeJets
