/-
A positive gap beyond the retained lifts makes every discarded term negligible.
-/
import FirstFoot.SharpScale

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {c δ v y : ℝ}

/-- A tail estimate stable under multiplication by exp(ct) and powers of t. -/
theorem cut (σ k : ℕ) (hδ : 0 < δ) {g : ℝ → ℤ → ℝ} {G : ℝ → ℝ}
    (hg : ∀ t, HasSum (g t) (G t))
    (hj : ∀ t j, scaledAtom σ k 0 y v t j = g t j ∨
      g t j = 0 ∧ c+δ ≤ cost v (j+y)-cost v y) :
    Fast (fun t => exp (c*t)*(exp (t*cost v y)*moment σ k y t (v*t)-G t)) 0 := by
  have hu := (scaled_sum σ k 0 y v one_pos).summable.norm
  apply Fast.compare hδ (C := exp c * ∑' j, ‖scaledAtom σ k 0 y v 1 j‖)
  intro t ht
  have hd := (scaled_sum σ k 0 y v (zero_lt_one.trans_le ht)).sub (hg t)
  simp only [Int.cast_zero,zero_add] at hd
  have h := hd.mul_left (exp (c*t))
  rw [sub_zero,← Real.norm_eq_abs,← h.tsum_eq,← tsum_mul_left,← tsum_mul_left]
  have hs := h.summable.norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun j => ?_) ((hu.mul_left _).mul_left _))
  rcases hj t j with he|⟨he,hh⟩
  · rw [he,sub_self,mul_zero,norm_zero]
    positivity
  rw [he,sub_zero,scaled_expr,scaled_expr,Int.cast_zero,zero_add,norm_mul (exp _),norm_mul _ (exp _),norm_mul _ (exp _),
    Real.norm_eq_abs (exp _),Real.norm_eq_abs (exp _),Real.norm_eq_abs (exp _),
    abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),
    mul_left_comm (exp (c*t)),mul_left_comm (exp c),mul_left_comm (exp (-(t-1)*δ))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht)]

theorem shifted (σ k : ℕ) (hv' : v < 1) (hy : 0 < y) (hu : y < v) :
    Fast (fun t => exp ((1-v)*t) *
      (exp (t*cost v y)*moment σ k y t (v*t) - y^k)) 0 := by
  have he : |v-2*y| < v := abs_lt.mpr ⟨by linarith,by linarith⟩
  refine cut σ k (sub_pos.mpr he) (g := fun _ j => if j = 0 then y^k else 0)
    (fun _ => hasSum_ite_eq (0:ℤ) _) ?_
  intro t j
  by_cases hj : j = 0
  · left
    subst j
    simp [scaled_expr,wave]
  right
  refine ⟨if_neg hj,?_⟩
  have hd := separation (l := 0) (v := v) (y := y) (by simpa using he.trans hv') hj
  simp only [Int.cast_zero,zero_add,Terminal.gap] at hd
  linarith only [hd]

theorem unit (σ k : ℕ) (hv : 1/2 ≤ v) (hv' : v < 1) :
    Next (1-v) 0 (fun t => moment σ k 0 t (v*t)) (pivot 0 k) (wave σ 1) := by
  let G := fun t => pivot 0 k + exp (-t*(1-v))*wave σ 1
  have h : Fast (fun t => exp ((1-v)*t) *
      (exp (t*cost v 0)*moment σ k 0 t (v*t) - G t)) 0 := by
    refine cut σ k (δ := 1) one_pos
      (fun t => (hasSum_ite_eq (0:ℤ) (pivot 0 k)).add
        (hasSum_ite_eq (1:ℤ) (exp (-t*(1-v))*wave σ 1))) ?_
    intro t j
    by_cases h0 : j = 0
    · left
      subst j
      simp [scaled_expr,pivot,wave,zero_pow_eq]
    by_cases h1 : j = 1
    · left
      subst j
      simp [scaled_expr,cost,mul_comm]
    right
    refine ⟨by simp [h0,h1],?_⟩
    simp only [cost,add_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    by_cases hp : 0 < j
    · have hj : (2:ℝ) ≤ j := by exact_mod_cast (show (2:ℤ) ≤ j by omega)
      nlinarith
    have hj : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith
  have ha := h.limit.add_const (wave σ 1)
  rw [zero_add] at ha
  apply ha.congr
  intro t
  have he : exp ((1-v)*t)*exp (-t*(1-v)) = 1 := by rw [← exp_add]; ring_nf; simp
  simp only [scale,pow_zero,mul_one,cost,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,exp_zero,one_mul,G]
  linear_combination -(wave σ 1)*he

end Sharp

end
end HeatKernel.FirstFoot
