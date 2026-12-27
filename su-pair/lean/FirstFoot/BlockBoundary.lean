/-
Two distinct boundary interactions control the acceleration
of a reflected block. It may contain just one site.
-/
import FirstFoot.BlockSpread

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

variable {n i j : ℕ} {T : ℝ} {X H : ℤ → ℝ} {K : ℝ → ℝ}

theorem Field.boundary (h : Field K X H) (hk : Interaction K) (hr : PeriodRow n T X)
    (hij : i < j) (hj : j+1 < i+n) (hb : BlockOrder n X i j 1) :
    K (spacing X j)-K (spacing X i) ≤ ∑ k ∈ Ico i j, H k := by
  let J := fun k l : ℕ => wrapped T K (X l-X k)
  let W := fun k l => J k l + J (i+j-1-k) (j+(i+n)-1-l)
  have hn (k) (hk' : k ∈ Ico i j) (l) (hl : l ∈ Ico j (i+n)) : 0 ≤ W k l := by
    have h1 := mem_Ico.mp hk'
    have h2 := mem_Ico.mp hl
    rw [← one_mul (W k l)]
    refine h.compare hk hr (by omega) (by omega) (by omega) (by omega) ?_
    rw [show (↑(j+(i+n)-1-l:ℕ):ℤ)-n = i+j-1-l by omega,
        show (↑(i+j-1-k:ℕ):ℤ) = i+j-1-k by omega]
    exact hb k hk' l hl
  have hp : W (j-1) j + W i (i+n-1) ≤ ∑ k ∈ Ico i j, ∑ l ∈ Ico j (i+n), W k l := by
    rw [sum_comm]
    have hs : ({j,i+n-1} : Finset ℕ) ⊆ Ico j (i+n) := by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rw [mem_Ico]; omega
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
      (fun l hl _ => sum_nonneg fun k hk' => hn k hk' l hl))
    rw [sum_pair (by omega : j ≠ i+n-1)]
    exact add_le_add
      (single_le_sum (fun k hk' => hn k hk' j (mem_Ico.mpr ⟨le_rfl,by omega⟩))
        (mem_Ico.mpr ⟨by omega,by omega⟩))
      (single_le_sum (fun k hk' => hn k hk' (i+n-1) (mem_Ico.mpr ⟨by omega,by omega⟩))
        (mem_Ico.mpr ⟨le_rfl,hij⟩))
  simp only [W,sum_add_distrib,reflected_sum] at hp
  rw [reflected_sum (fun k => ∑ l ∈ Ico j (i+n), J k l) i j,
    show i+j-1-(j-1) = i by omega, show j+(i+n)-1-j = i+n-1 by omega,
    show i+j-1-i = j-1 by omega,show j+(i+n)-1-(i+n-1) = j by omega] at hp
  rw [h.across hk hr hij.le (by omega)]
  apply le_trans (h.edge_spread hk hr hij (by omega) hb)
  change J (j-1) j+J i (i+n-1) ≤ ∑ k ∈ Ico i j, ∑ l ∈ Ico j (i+n), J k l
  linarith only [hp]

end
end HeatKernel.FirstFoot
