/-
Three real tilts give two order tests and a lower bound at the selected coefficient.
-/
import FirstFoot.SliceSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {j : ℕ} {k : ℤ}

theorem high (h : (j:ℤ) < k) : 3 ≤ alpha j 2 k := by
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast (show (j:ℤ)+1 ≤ k by omega)
  exact le_trans (by linarith only [he]) (add_one_le_exp (((k:ℝ)-j)*2))

theorem low (h : k < j) : 3 ≤ alpha j (-2) k := by
  have he : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
  exact le_trans (by linarith only [he]) (add_one_le_exp (((k:ℝ)-j)*(-2)))

theorem isolate {u : ℤ → ℝ} (hu : ∀ i, 0 ≤ u i) (j : ℕ)
    {F : ℝ → ℝ} (hf : ∀ s, HasSum (fun i => alpha j s i * u i) (F s)) :
    3*F 0 - F 2 - F (-2) ≤ u j ∧ u j ≤ F 0 := by
  have hz : HasSum u (F 0) := (hf 0).congr_fun fun k => by simp [alpha]
  refine ⟨hasSum_le (fun i => ?_) (((hz.mul_left 3).sub (hf 2)).sub (hf (-2)))
    (hasSum_ite_eq (j:ℤ) _),?_⟩
  · rcases lt_trichotomy i (j:ℤ) with h|h|h
    · rw [if_neg h.ne]
      have he : 0 ≤ alpha j 2 i := (exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_right (low h) (hu i),mul_nonneg he (hu i)]
    · subst i; simp only [alpha,Int.cast_natCast,sub_self,zero_mul,exp_zero,one_mul,if_true]
      exact le_of_eq (by ring)
    · rw [if_neg h.ne']
      have he : 0 ≤ alpha j (-2) i := (exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_right (high h) (hu i),mul_nonneg he (hu i)]
  rw [← hz.tsum_eq]
  exact hz.summable.le_tsum _ (fun i _ => hu i)

end SliceLimit

end
end HeatKernel.FirstFoot
