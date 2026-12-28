/-
Bounds used for term-by-term differentiation in the angle. The time
derivatives act on the spectral multipliers.
-/
import ClassicalGroups.Generator

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {t : ℝ}

def wave (i : ℕ) (t u : ℝ) := G.scalar i t (point u)

def velocity (i : ℕ) (t u : ℝ) := ∑' k, G.grad k u * G.amplitude i k t

theorem velocity_sum (i : ℕ) (ht : 0 < t) (u : ℝ) :
    Summable (fun k => G.grad k u * G.amplitude i k t) := by
  apply Summable.of_norm_bounded (G.amplitude_weight i ht (by norm_num : (0:ℝ) ≤ 12))
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (G.grad_bound _ _) (norm_nonneg _)

theorem wave_deriv (i : ℕ) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (G.wave i t) (G.velocity i t u) u := by
  have he : G.wave i t = fun v => ∑' k, G.orb k v * G.amplitude i k t :=
    funext fun v => G.scalar_eq i t (point v)
  rw [he]
  refine hasDerivAt_tsum (g := fun k v => G.orb k v * G.amplitude i k t)
    (g' := fun k v => G.grad k v * G.amplitude i k t)
    (G.amplitude_weight i ht (by norm_num : (0:ℝ) ≤ 12))
    (fun k v => (G.orb_deriv k v).mul_const _) ?_
    (G.scalar_hasSum i ht (point u)).summable u
  intro k v
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (G.grad_bound _ _) (norm_nonneg _)

theorem rate_orb {a k : ℕ} (h : a ≤ k) (u : ℝ) :
    ‖G.orb a u * G.rate k‖ ≤ 4 * 24^k := by
  rw [norm_mul, Real.norm_of_nonneg (G.rate_nn _)]
  have he : ‖G.orb a u‖ ≤ 6^k := (G.q_bound _ _).trans (pow_le_pow_right₀ (by norm_num) h)
  exact (mul_le_mul he (G.rate_le k) (G.rate_nn _) (by positivity)).trans_eq (by
    rw [show (24:ℝ) = 6*4 by norm_num,mul_pow]; ring)

theorem weighted_rate_sum (i : ℕ) (ht : 0 < t) (u : ℝ) (a : ℕ → ℕ)
    (h : ∀ k, a k ≤ k) :
    Summable fun k => G.orb (a k) u * G.rate k * G.amplitude i k t := by
  apply Summable.of_norm_bounded ((G.amplitude_weight i ht (by norm_num : (0:ℝ) ≤ 24)).mul_left 4)
  intro k
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G.rate_orb (h k) _) (norm_nonneg _)

theorem next_amplitude (i k : ℕ) (ht : 0 < t) :
    G.amplitude (i+1) k t = G.rate (k+1) * G.amplitude i (k+1) t -
      G.rate k * G.amplitude i k t := by
  have h := ((G.limit_jet i (k+1) ht).const_mul (G.rate (k+1))).sub
    ((G.limit_jet i k ht).const_mul (G.rate k))
  exact tendsto_nhds_unique_of_eventuallyEq (G.limit_jet (i+1) k ht) h
    (Eventually.of_forall fun m => G.jet_next m i k t)

theorem weighted_rate_tsum (i : ℕ) (ht : 0 < t) (u : ℝ) :
    (∑' k, G.rate k * (G.orb (k-1) u - G.orb k u) * G.amplitude i k t) = G.wave (i+1) t u := by
  have ha := G.weighted_rate_sum i ht u (fun k => k-1) (fun k => Nat.sub_le ..)
  have hb := G.weighted_rate_sum i ht u (fun k => k) (fun _ => le_rfl)
  have he (k : ℕ) : G.rate k * (G.orb (k-1) u - G.orb k u) * G.amplitude i k t =
      G.orb (k-1) u * G.rate k * G.amplitude i k t - G.orb k u * G.rate k * G.amplitude i k t :=
    by ring
  simp_rw [he]
  rw [ha.tsum_sub hb,ha.tsum_eq_zero_add]
  simp only [rate_zero,mul_zero,zero_mul,zero_add]
  rw [← Summable.tsum_sub ((summable_nat_add_iff 1).mpr ha) hb,wave,scalar_eq]
  exact tsum_congr fun k => by simp only [next_amplitude _ _ _ ht,orb,Nat.add_sub_cancel]; ring
end Family
end
end HeatKernel.ClassicalGroups
