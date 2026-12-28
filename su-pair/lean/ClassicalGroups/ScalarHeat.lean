/-
The infinite scalar heat jets solve the weighted angular heat equation
at every angle and positive time, with uniform bounds for derivatives.
-/
import ClassicalGroups.WeightedSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {t : ℝ}

theorem wave_gen (i : ℕ) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun v => G.weight v * G.velocity i t v)
      (G.weight u * G.wave (i+1) t u) u := by
  let g := fun k v => G.weight v * G.grad k v * G.amplitude i k t
  let d := fun k v => G.weight v * (G.rate k * (G.orb (k-1) v - G.orb k v)) * G.amplitude i k t
  have hg (k : ℕ) (v : ℝ) : HasDerivAt (g k) (d k v) v := (G.orb_gen k v).mul_const _
  have h0 : Summable fun k => g k u := by
    simp only [g,mul_assoc]
    exact (G.velocity_sum i ht u).mul_left _
  have hd (k : ℕ) (v : ℝ) : ‖d k v‖ ≤ 16 * (24^k * ‖G.amplitude i k t‖) := by
    have he : d k v = G.weight v * (G.orb (k-1) v * G.rate k - G.orb k v * G.rate k) *
        G.amplitude i k t := by unfold d; ring
    rw [he,norm_mul,norm_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul (G.weight_le _) (norm_sub_le ..) (norm_nonneg _) (by norm_num)).trans ?_
    linarith [G.rate_orb (Nat.sub_le k 1) v, G.rate_orb (le_refl k) v]
  have h := hasDerivAt_tsum
    ((G.amplitude_weight i ht (by norm_num : (0:ℝ) ≤ 24)).mul_left 16) hg hd h0 u
  have he : (fun v => ∑' k, g k v) = fun v => G.weight v * G.velocity i t v :=
    funext fun v => by simp only [g,velocity,mul_assoc,tsum_mul_left]
  rw [he] at h
  refine h.congr_deriv ?_
  rw [← weighted_rate_tsum _ i ht,← tsum_mul_left]
  exact tsum_congr fun k => mul_assoc ..

theorem multiplier_time (i j : ℕ) (t : ℝ) :
    HasDerivAt (G.multiplier i j) (G.multiplier (i+1) j t) t := by
  apply (((hasDerivAt_id' t).const_mul (-G.rate j)).exp.const_mul ((-G.rate j)^i)).congr_deriv
  rw [multiplier,pow_succ]
  ring

theorem multiplier_order (i j : ℕ) {s t : ℝ} (h : s ≤ t) :
    ‖G.multiplier i j t‖ ≤ ‖G.multiplier i j s‖ := by
  simp only [multiplier,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
    (neg_nonpos.mpr (G.rate_nn _)))) (norm_nonneg _)

theorem scalar_time (i : ℕ) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => G.scalar i s z) (G.scalar (i+1) t z) t := by
  let f := fun (a j : ℕ) (s : ℝ) => G.multiplier a j s * G.mode j z
  have hh : t ∈ Set.Ioi (t/2) := half_lt_self ht
  have h := hasDerivAt_tsum_of_isPreconnected (g := f i) (g' := f (i+1))
    (G.scalar_series (i+1) (half_pos ht) z).summable.norm isOpen_Ioi isPreconnected_Ioi
    (fun j s _ => (G.multiplier_time i j s).mul_const _)
    (fun j s hs => by
      simp only [f,norm_mul]
      exact mul_le_mul_of_nonneg_right (G.multiplier_order _ _ hs.le) (norm_nonneg _))
    hh (G.scalar_series i ht z).summable hh
  rw [← (G.scalar_series (i+1) ht z).tsum_eq]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (G.scalar_series i hs z).tsum_eq.symm

theorem wave_time (i : ℕ) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun s => G.wave i s u) (G.wave (i+1) t u) t := G.scalar_time i ht (point u)
end Family
end
end HeatKernel.ClassicalGroups
