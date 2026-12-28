/-
Absolute rearrangement of the spectral series. A geometric majorant on
the product index set controls the change of polynomial basis.
-/
import ClassicalGroups.Characters

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {t B : ℝ}

theorem expand_cutoff (i j : ℕ) :
    G.expand i (fun k => G.cutoff k j) = if i = j then 1 else 0 := by
  have h : G.mean (fun x => G.mode i x * G.mode j x) =
      G.expand i (fun k => G.cutoff k j) * G.mode j 1 := by
    have e : (fun x => G.mode i x * G.mode j x) = fun x =>
        ∑ k ∈ range (i+1), G.coeff i k * (G.q k x * G.mode j x) := by
      funext x
      rw [mode,expand,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => mul_assoc ..
    rw [e,G.mean_sum _ (fun k x => G.coeff i k * (G.q k x * G.mode j x)) (by intros; fun_prop)]
    simp only [mean_smul,mode_mean,expand,Finset.sum_mul,mul_assoc]
  rw [orthogonality] at h
  apply mul_right_cancel₀ (G.mode_pole_pos j).ne'
  simpa only [ite_mul,one_mul,zero_mul] using h.symm

theorem double_sum (i : ℕ) (ht : 0 < t) {v : ℕ → ℝ}
    (hb : 1 ≤ B) (hv : ∀ k, ‖v k‖ ≤ B^k) :
    Summable (Function.uncurry (fun j k => v k * G.term i k j t)) := by
  have hB : 0 ≤ B := zero_le_one.trans hb
  have hb' (j : ℕ) : 0 ≤ G.bound i t j := (norm_nonneg _).trans (G.term_bound i 0 j t)
  have h := (G.bound_weight i ht (show 0 ≤ 2*B by positivity)).mul_of_nonneg
    (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))
    (fun j => mul_nonneg (by positivity) (hb' j)) (fun k => by change 0 ≤ (1/2:ℝ)^k; positivity)
  apply Summable.of_norm_bounded h
  rintro ⟨j,k⟩
  simp only [Function.uncurry,norm_mul]
  by_cases hkj : k ≤ j
  · refine (mul_le_mul (hv k) (G.term_bound i k j t) (norm_nonneg _) (by positivity)).trans ?_
    have hk : B^k ≤ (2*B)^j * (1/2:ℝ)^k := by
      calc
        _ = (2*B)^k * (1/2:ℝ)^k := by rw [← mul_pow]; ring_nf
        _ ≤ _ := by
          gcongr
          linarith
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hk (hb' _)
  simp only [term,G.coeff_vanish (not_le.mp hkj),mul_zero,zero_mul,norm_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (hb' _)) (by positivity)

def multiplier (i j : ℕ) (t : ℝ) := (-G.rate j)^i * exp (-G.rate j * t)

theorem transform (i : ℕ) (ht : 0 < t) {v : ℕ → ℝ} (hb : 1 ≤ B)
    (hv : ∀ k, ‖v k‖ ≤ B^k) :
    HasSum (fun j => G.multiplier i j t * G.expand j v)
      (∑' k, v k * G.amplitude i k t) := by
  have h := G.double_sum i ht hb hv
  have e (j : ℕ) : ∑' k, v k * G.term i k j t =
      G.multiplier i j t * G.expand j v := by
    rw [tsum_eq_sum (s := range (j+1))]
    · rw [expand,mul_sum]
      exact sum_congr rfl fun k _ => by unfold multiplier term; ring
    · intro k hk
      simp at hk
      simp [term,G.coeff_vanish (by omega : j < k)]
  simp only [amplitude,← tsum_mul_left]
  rw [Summable.tsum_comm (f := fun j k => v k * G.term i k j t) h]
  simp_rw [e]
  have h' := h.prod
  simp only [Function.uncurry,e] at h'
  exact h'.hasSum

theorem dual_sum (i j : ℕ) (ht : 0 < t) :
    ∑' k, G.cutoff k j * G.amplitude i k t = G.multiplier i j t := by
  have h := G.transform i ht (v := fun k => G.cutoff k j)
    (B := 1) le_rfl (fun k => by rw [Real.norm_of_nonneg (G.cutoff_nn k j),one_pow]; exact G.cutoff_le k j)
  simpa [expand_cutoff] using h.tsum_eq.symm
end Family
end
end HeatKernel.ClassicalGroups
