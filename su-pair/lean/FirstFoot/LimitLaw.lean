/-
Limit law, normalization and a summable envelope for all finite stages.
-/
import FirstFoot.PartialLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

structure Converges (p : ℕ → IntegerLaw) (q : IntegerLaw) : Prop where
  entries : ∀ j, Tendsto (fun n => (p n).mass j) atTop (𝓝 (q.mass j))
  bound : ∃ C : ℝ, 0 < C ∧ ∀ n j, (p n).mass j ≤ C*q.mass j

namespace Active

variable {f : ℕ → IntegerLaw} (h : Active f)
include h

theorem limit_at {r : ℝ} (hr : 0 < r) (ht : Tendsto (still f) atTop (𝓝 r))
    (j : ℤ) : ∃ y : ℝ, Tendsto (fun n => (partialLaw f n).mass j) atTop (𝓝 y) ∧
      ∀ n, (partialLaw f n).mass j ≤ (1/r)*y := by
  have hb : BddAbove (Set.range fun n => (partialLaw f n).mass j/still f n) := by
    refine ⟨1/r,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_le_div₀ zero_le_one ((partialLaw f n).le_one _) hr (h.still_anti.le_of_tendsto ht n)
  have hh := tendsto_atTop_ciSup (h.inc j) hb
  refine ⟨_,(hh.mul ht).congr (fun n => div_mul_cancel₀ _ (h.still_pos n).ne'),?_⟩
  intro n
  have ht' : still f n ≤ 1 := by
    simpa [still] using h.still_anti (Nat.zero_le n)
  rw [← mul_assoc,mul_right_comm,one_div,inv_mul_cancel₀ hr.ne',one_mul]
  exact le_trans (le_div_self ((partialLaw f n).positive _) (h.still_pos _) ht')
    ((h.inc j).ge_of_tendsto hh n)

theorem exists_limit : ∃ p : IntegerLaw, Converges (partialLaw f) p := by
  obtain ⟨r,hr,ht⟩ := h.survive
  choose u hu hb using h.limit_at hr ht
  have h0 (j : ℤ) : 0 ≤ u j := ge_of_tendsto' (hu j) fun n => (partialLaw f n).positive j
  have hs : Summable u := by
    refine summable_of_sum_le (c := 1) h0 fun J => ?_
    refine le_of_tendsto' (tendsto_finsetSum J (fun j _ => hu j)) fun n => ?_
    have H := (partialLaw f n).probability
    exact (H.summable.sum_le_tsum J (fun j _ => (partialLaw f n).positive j)).trans_eq H.tsum_eq
  have hv : HasSum u 1 := by
    have ht' : Tendsto (fun n => ∑' j, (partialLaw f n).mass j) atTop (𝓝 (∑' j, u j)) := by
      refine tendsto_tsum_of_dominated_convergence (hs.mul_left (1/r)) hu
        (Eventually.of_forall fun n j => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg ((partialLaw f n).positive _)]
      exact hb j n
    simp_rw [fun n => (partialLaw f n).probability.tsum_eq] at ht'
    rw [← tendsto_nhds_unique ht' tendsto_const_nhds]
    exact hs.hasSum
  have hi : Summable fun j : ℤ => (j:ℝ)*u j := by
    refine summable_abs_iff.mp (summable_of_sum_le (c := ∑' i, (f i).size)
      (fun j => abs_nonneg _) fun J => ?_)
    have hlim (j : ℤ) := ((hu j).const_mul (j:ℝ)).abs
    refine le_of_tendsto' (tendsto_finsetSum J (fun j _ => hlim j)) fun n => ?_
    have H := (partialLaw f n).integrable.abs
    have he := H.sum_le_tsum J (fun j _ => abs_nonneg _)
    simp_rw [abs_mul,fun j => abs_of_nonneg ((partialLaw f n).positive j)]
    simp_rw [abs_mul,fun j => abs_of_nonneg ((partialLaw f n).positive j)] at he
    exact he.trans (h.uniform n)
  exact ⟨⟨u,h0,hv,hi⟩,hu,1/r,by positivity, fun n j => hb j n⟩

end Active

end IntegerLaw

end
end HeatKernel.FirstFoot
