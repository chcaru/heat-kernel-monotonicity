/-
Joint continuity of the scalar time jets, locally uniformly away from
zero time. No restrictions are placed on the angles.
-/
import ClassicalGroups.ScalarHeat

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

theorem wave_amplitude (i j : ℕ) (t u : ℝ) :
    G.multiplier i j t * G.osc j u =
    ∑' k, G.q k (point u) * G.term i k j t := by
  rw [tsum_eq_sum (s := range (j+1))]
  · rw [osc,mode,expand,mul_sum]
    exact sum_congr rfl fun k _ => by unfold multiplier term; ring
  · intro k hk
    simp at hk
    simp [term,G.coeff_vanish (show j < k by omega)]

theorem joint_bound (i : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ j u, ‖G.multiplier i j t * G.osc j u‖ ≤ b j := by
  have hh := G.double_sum i ht (v := fun k => 6^k)
    (show (1:ℝ) ≤ 6 by norm_num) (fun k => by rw [Real.norm_of_nonneg (by positivity)])
  refine ⟨_,hh.norm.prod,fun j u => ?_⟩
  have h (j : ℕ) : Summable fun k => ‖(6:ℝ)^k * G.term i k j t‖ :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hh.norm).1 j
  have he (k : ℕ) : ‖G.q k (point u) * G.term i k j t‖ ≤ ‖(6:ℝ)^k * G.term i k j t‖ := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 6^k by positivity)]
    exact mul_le_mul_of_nonneg_right (G.q_bound _ _) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he (h j)
  rw [wave_amplitude]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum he (h j))

theorem wave_joint (i : ℕ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => G.wave i p.1 p.2) (t,u) := by
  obtain ⟨b,hb,hh⟩ := G.joint_bound i (half_pos ht)
  let U := {p : ℝ × ℝ | t/2 < p.1}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have h : ContinuousOn (fun p : ℝ × ℝ => ∑' j, G.multiplier i j p.1 * G.osc j p.2) U := by
    refine continuousOn_tsum (f := fun j (p : ℝ × ℝ) => G.multiplier i j p.1 * G.osc j p.2)
      (fun j => (show Continuous _ by unfold multiplier osc; fun_prop).continuousOn) hb ?_
    intro j p hp
    refine le_trans ?_ (hh j p.2)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (G.multiplier_order i j (le_of_lt hp)) (norm_nonneg _)
  apply (h.continuousAt (ho.mem_nhds (show (t,u) ∈ U from half_lt_self ht))).congr
  filter_upwards [ho.mem_nhds (show (t,u) ∈ U from half_lt_self ht)] with p hp
  exact (G.scalar_series i (lt_trans (half_pos ht) hp) (point p.2)).tsum_eq
end Family
end
end HeatKernel.ClassicalGroups
