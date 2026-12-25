/-
Only the isolated mode survives in each row.
-/
import FirstFoot.SlopeGap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {n : ℕ} {t : ℝ}

theorem isolate_limit (i : Fin n) (r : ℕ) (y v : ℝ) (l : ℤ) :
    Tendsto (fun t => summand i r y t v l) (𝓝[>] (0:ℝ))
      (𝓝 (if l = i.val then character (n-1) r y v i.val else 0)) := by
  by_cases hl : l = i.val
  · subst l
    simp only [summand,decay_exp,sub_self,mul_zero,neg_zero,zero_mul,exp_zero,
      Complex.ofReal_one,one_mul,isolate_eval,if_true]
    exact tendsto_const_nhds
  rw [if_neg hl]
  rcases separation i l with h|h|h
  · simp only [summand,h,zero_mul,mul_zero]
    exact tendsto_const_nhds
  · contradiction
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (decay_limit (i := i) h)).mul_const (isolate i l * character (n-1) r y v l)
  rw [Complex.ofReal_zero,zero_mul] at hh
  exact hh

theorem dominate (i : Fin n) (r : ℕ) (y v : ℝ) (ht : 0 < t) (hu : t ≤ 1) (l : ℤ) :
    ‖summand i r y t v l‖ ≤ ‖summand i r y 1 v l‖ := by
  have hd : isolate i l = 0 ∨ (freq (n-1) i.val)^2 ≤ (freq (n-1) l)^2 := by
    rcases separation i l with h|h|h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
    exact Or.inr h.le
  rcases hd with h|h
  · simp [summand,h]
  have hp (a : ℝ) : 0 < decay i a l := div_pos (exp_pos _) (exp_pos _)
  simp only [summand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp _)]
  exact mul_le_mul_of_nonneg_right (decay_le (i := i) h ht hu) (by positivity)

theorem unique_mode (i : Fin n) (r : ℕ) (y v : ℝ) :
    Tendsto (fun t => ∑' l, summand i r y t v l) (𝓝[>] (0:ℝ))
      (𝓝 (character (n-1) r y v i.val)) := by
  have he := tendsto_tsum_of_dominated_convergence
    (isolate_sum i r y v (by norm_num : (0:ℝ) < 1)).summable.norm (isolate_limit i r y v)
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ l, ‖summand i r y t v l‖ ≤ ‖summand i r y 1 v l‖ from by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
      exact dominate i r y v ht.1 ht.2.le)
  simpa only [tsum_ite_eq] using he

end SlopeLimit

end
end HeatKernel.FirstFoot
