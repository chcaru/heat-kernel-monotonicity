/-
Strict positivity for every ordered minor. The finite systems imply monotonicity
after rescaling. Analyticity then excludes an initial interval of zeros.
-/
import ClassicalGroups.TimeSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {K : Fin r → ℕ} {t : ℝ}

def leading (K : Fin r → ℕ) :=
  (Matrix.of (fun a i : Fin r => (-G.rate (K a))^i.rev.val * G.coeff (K a) (K a))).det

theorem leading_factor (K : Fin r → ℕ) :
    G.leading K = (∏ a, G.coeff (K a) (K a)) *
    ((Matrix.vandermonde fun a => -G.rate (K a)).submatrix id Fin.revPerm).det := by
  rw [leading, ← Matrix.det_mul_column]
  congr 1
  ext a i
  exact mul_comm _ _

theorem leading_ne (hk : StrictMono K) : G.leading K ≠ 0 := by
  rw [leading_factor, Matrix.det_permute']
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun a _ => (G.coeff_pos _).ne') (mul_ne_zero ?_ ?_)
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := r))) with h|h <;>
      rw [h] <;> norm_num
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h =>
      hk.injective (G.rate_mono.injective (neg_injective h))

theorem limit_leading (K : Fin r → ℕ) :
    Tendsto (fun t => exp (G.energy K * t) * G.minor K t) atTop (𝓝 (G.leading K)) := by
  let p := fun t a i => exp (G.rate (K a) * t) * G.block r t (K a) i
  have he (t : ℝ) : (Matrix.of (p t)).det = exp (G.energy K * t) * G.minor K t := by
    rw [minor, energy, Finset.sum_mul, Real.exp_sum, ← Matrix.det_mul_column]
    rfl
  simp_rw [← he]
  exact det_limit (p := p) (M := fun a i => (-G.rate (K a))^i.rev.val * G.coeff (K a) (K a))
    fun a i => G.rescaled_limit i.rev (K a)

theorem minor_nn (hk : StrictMono K) (ht : 0 < t) : 0 ≤ G.minor K t :=
  ge_of_tendsto' (G.minor_limit K ht) fun m => (G.cut_nonneg m hk).1 t ht.le

theorem weighted_minor_mono (hk : StrictMono K) :
    MonotoneOn (fun t => exp (G.energy K * t) * G.minor K t) (Set.Ioi 0) := by
  intro s hs u hu h
  exact le_of_tendsto_of_tendsto ((G.minor_limit K hs).const_mul _)
    ((G.minor_limit K hu).const_mul _) (Eventually.of_forall fun m =>
    (G.cut_nonneg m hk).2 (Set.mem_Ici.mpr (le_of_lt hs)) (Set.mem_Ici.mpr (le_of_lt hu)) h)

theorem leading_pos (hk : StrictMono K) : 0 < G.leading K := by
  refine lt_of_le_of_ne ?_ (G.leading_ne hk).symm
  apply ge_of_tendsto (G.limit_leading K)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact mul_nonneg (exp_pos _).le (G.minor_nn hk ht)

theorem minor_pos (hk : StrictMono K) (ht : 0 < t) : 0 < G.minor K t := by
  by_contra! he
  have hz : G.minor K =ᶠ[𝓝 (t/2)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (half_pos ht) (half_lt_self ht)] with s hs
    have h := G.weighted_minor_mono hk hs.1 ht hs.2.le
    have h' := h.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le he)
    exact le_antisymm (nonpos_of_mul_nonpos_right h' (exp_pos _)) (G.minor_nn hk hs.1)
  have hz' := (G.minor_analytic K).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi (Set.mem_Ioi.mpr (half_pos ht)) hz
  apply (G.leading_pos hk).not_ge
  apply le_of_tendsto (G.limit_leading K)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp [hz' (Set.mem_Ioi.mpr hs)]
end Family
end
end HeatKernel.ClassicalGroups
