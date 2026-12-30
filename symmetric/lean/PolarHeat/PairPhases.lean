/-
Counting the pairs with and without the exceptional phase.
-/
import PolarHeat.CyclicPhases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

lemma pair_count (hn : 4 ≤ n) (j : Fin n) :
    let S := powersetCard 2 (univ : Finset (Fin n))
    ((S.filter fun s => j ∈ s).card:ℝ) = n-1 ∧
    ((S.filter fun s => j ∉ s).card:ℝ) = ((n:ℝ)-1)*(n-2)/2 := by
  intro S
  have he : (S.filter fun s => j ∈ s).card = n-1 := by
    simpa [S] using card_filter_powersetCard_subset {j} univ 2 (subset_univ _) (by simp)
  have hx : ((S.filter fun s => j ∈ s).card:ℝ) = n-1 := by
    rw [he,Nat.cast_sub (by omega),Nat.cast_one]
  have ht := card_filter_add_card_filter_not (s := S) (fun s => j ∈ s)
  have hu := congrArg (fun a : ℕ => (a:ℝ)) ht
  rw [Nat.cast_add,hx,show S.card = n.choose 2 by simp [S],Nat.cast_choose_two] at hu
  exact ⟨hx,by linarith⟩

lemma Frame.pair_phase (h : Frame r e) (i j) (u : ℝ) (hs : s.card = 2) :
    ∏ k ∈ s, phase r e (track e i j u) k =
      if j ∈ s then cis ((2-n:ℝ)*u) else cis (2*u) := by
  by_cases hj : j ∈ s
  · rw [if_pos hj,← mul_prod_erase s _ hj,h.phase_track,if_pos rfl]
    rw [prod_congr rfl (g := fun _ => cis u) (fun k hk => by
      rw [h.phase_track,if_neg (mem_erase.mp hk).1]),prod_const,card_erase_of_mem hj,hs]
    norm_num
    rw [← cis_add]
    congr 1
    ring
  rw [if_neg hj,prod_congr rfl (g := fun _ => cis u)
    (fun k hk => by rw [h.phase_track,if_neg (show k ≠ j from by rintro rfl;contradiction)]),
    prod_const,hs,pow_two,← cis_add,two_mul]

end
end PolarHeat.TypeA
