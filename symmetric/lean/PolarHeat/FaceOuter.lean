/-
Local logarithmic estimates absorb derivatives of the test on the complement of the regular ball.
-/
import PolarHeat.FaceTail

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


lemma compact_bound [CompactSpace X] {U : Type} [NormedAddCommGroup U] {f : X → U}
    (hc : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C,fun x => hC x trivial⟩

lemma Bounds.outer [CompactSpace X] (h : Bounds P) {δ : ℝ} (hδ : 0 < δ)
    (he : 0 < ε) (he' : ε < 1) (a b L : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ τ, 0 < τ → τ ≤ 1 → ∀ x, δ ≤ ‖P.offset ε x‖ →
    P.Outer t ε τ a b L x := by
  obtain ⟨K,hK⟩ := compact_bound (f := P.offset ε) (by unfold offset;fun_prop)
  obtain ⟨M,hM⟩ := compact_bound (f := fun x => P.correction x - L - b*⟪P.y x,P.d⟫)
    (by unfold correction;fun_prop)
  let C := max K (max (M+|a|) ‖P.d‖)
  have hd : ‖P.d‖ ≤ C := le_max_of_le_right (le_max_right ..)
  have hm : M+|a| ≤ C := le_max_of_le_right (le_max_left ..)
  have hc := (norm_nonneg _).trans hd
  filter_upwards [h.outside hδ he he' C,self_mem_nhdsWithin] with t hh ht τ hτ hτ' x hx
  have ht' : 0 < t := ht
  have hg := P.positive_gaussian (mul_pos he ht') x
  have hp := P.cutoff (t-ε*t) (sub_pos.mpr (mul_lt_of_lt_one_left ht' he')) x
  have hk : ‖P.offset ε x‖ ≤ C := (hK x).trans (le_max_left ..)
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hg.le) (hh x hx)
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul hk (le_add_of_nonneg_left hp) (norm_nonneg _) hc))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hg.le) (hh x hx)
  rw [defect,mul_add,add_comm (C*_)]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (sub_pos.mpr he')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  rw [abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_right _ hp
  rw [show P.correction x-(L+τ*a)-b*⟪P.y x,P.d⟫ =
    P.correction x-L-b*⟪P.y x,P.d⟫-τ*a by ring]
  refine (abs_sub _ _).trans (le_trans (add_le_add ?_ ?_) hm)
  · exact (Real.norm_eq_abs _).symm.trans_le (hM x)
  rw [abs_mul,abs_of_pos hτ];exact mul_le_of_le_one_left (abs_nonneg _) hτ'

end Patch
end
end PolarHeat.Face
