/-
Positive initial time derivative in every nontrivial degree, and isolation of the possible transition times.
-/
import ClassicalGroups.PhysicalTime
import Mathlib.Topology.Compactness.CountablyCompact

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem early (hn : 2 ≤ n) (b : Fin n) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv (F b) t := by
  have he : Tendsto (fun t : ℝ => π^2/t) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop
      (by positivity : 0 < π^2)
  filter_upwards [self_mem_nhdsWithin,he.eventually (fixed_negative hn),
    he.eventually (plateau_fixed hn)] with t ht hs hp
  rw [derivative b ht hp]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (value_pos b ht) ht)) hs

theorem finite_times (hn : 5 ≤ n) (b : Fin n) :
    {t : ℝ | 0 < t ∧ deriv (F b) t = 0}.Finite := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨l,hl,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {t | 0 < deriv (F b) t} ∈ 𝓝[>] (0:ℝ) from early h2 b)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (Transitions.late hn b)
  have hi : {t : ℝ | 0 < t ∧ deriv (F b) t = 0} ⊆ Set.Icc l u := by
    intro t h
    exact ⟨le_of_not_gt fun he => (show 0 < deriv (F b) t from hs ⟨h.1,he⟩).ne' h.2,
      le_of_not_gt fun he => (hu t he.le).ne h.2⟩
  by_contra he
  obtain ⟨a,ha,hf⟩ := isCompact_Icc.isCountablyCompact.exists_accPt_of_infinite hi he
  have hd : AnalyticOnNhd ℝ (deriv (F b)) (Set.Ioi 0) :=
    (Transitions.time_analytic h2 b).deriv
  have hz := hd.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi
    (show a ∈ Set.Ioi 0 from lt_of_lt_of_le hl ha.1)
    ((accPt_iff_frequently_nhdsNE.mp hf).mono (fun _ h => h.2))
  exact (hu u le_rfl).ne (hz (lt_of_lt_of_le hl (ha.1.trans ha.2)))
end
end HeatKernel.FirstFoot.ShortTime
