/-
One fixed Gaussian dominates the normalized series down to time zero.
-/
import FirstFoot.DualGap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ} {t : ℝ} {l : ℤ} {i : Fin n}

theorem gap_weak (i : Fin n) (l : ℤ) :
    cardinal i l = 0 ∨ (freq n i.val)^2 ≤ (freq n l)^2 := by
  rcases gap i l with h|h|⟨h,h0⟩|h
  · exact Or.inl h
  · exact Or.inr (by rw [h])
  · right
    rw [h,h0]
    simp only [freq,Int.cast_natCast,Nat.cast_zero]
    exact le_of_eq (by ring)
  exact Or.inr h.le

theorem dominate (i : Fin n) (r : ℕ) (y v : ℝ) (ht : 0 < t) (hu : t ≤ 1) (l : ℤ) :
    ‖piece i r y t v l‖ ≤ ‖piece i r y 1 v l‖ := by
  rcases gap_weak i l with h|h
  · simp [piece,h]
  have hp (a : ℝ) : 0 < ratio i a l := div_pos (exp_pos _) (exp_pos _)
  simp only [piece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp _)]
  exact mul_le_mul_of_nonneg_right (ratio_le h ht hu) (by positivity)

def keep (i : Fin n) (r : ℕ) (y v : ℝ) (l : ℤ) : ℂ :=
  if (freq n i.val)^2 = (freq n l)^2 then cardinal i l * character n r y v l else 0

theorem piece_limit (i : Fin n) (r : ℕ) (y v : ℝ) (l : ℤ) :
    Tendsto (fun t => piece i r y t v l) (𝓝[>] (0:ℝ)) (𝓝 (keep i r y v l)) := by
  unfold keep
  split_ifs with he
  · simp only [piece,ratio_exp,he,sub_self,mul_zero,neg_zero,zero_mul,exp_zero,
      Complex.ofReal_one,one_mul]
    exact tendsto_const_nhds
  rcases gap_weak i l with h|h
  · simp only [piece,h,zero_mul,mul_zero]
    exact tendsto_const_nhds
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (ratio_limit (h.lt_of_ne he))).mul_const (cardinal i l * character n r y v l)
  rw [Complex.ofReal_zero,zero_mul] at hh
  exact hh

theorem sum_limit (i : Fin n) (r : ℕ) (y v : ℝ) :
    Tendsto (fun t => ∑' l, piece i r y t v l) (𝓝[>] (0:ℝ)) (𝓝 (∑' l, keep i r y v l)) := by
  refine tendsto_tsum_of_dominated_convergence
    (mix_sum i r y v (by norm_num : (0:ℝ) < 1)).summable.norm (piece_limit i r y v) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
  exact dominate i r y v ht.1 ht.2.le

end DualHeat

end
end HeatKernel.FirstFoot
