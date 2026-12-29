/-
Equality in the lower bound leaves one exceptional coordinate differing by a unit.
-/
import PolarHeat.CoordinatePairs

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



namespace Spacing

variable {n : ℕ} {a b : Fin n → ℝ} {s : Finset (Fin n)} {i j : Fin n}


lemma boundary (h : Integral a) (hi : a i ≠ a j) :
    2*(n-1:ℝ) ≤ linear a ∧ (linear a ≤ 2*(n-1:ℝ) → ∃ p,
      ∀ u v, |a u - a v| = |marker {p} u - marker {p} v|) := by
  classical
  let S := univ.filter (fun u => a u = a i)
  have hS (u) : u ∈ S ↔ a u = a i := by simp [S]
  have hu : S.Nonempty := ⟨i,(hS i).mpr rfl⟩
  have hv : Sᶜ.Nonempty := ⟨j,mem_compl.mpr (mt (hS j).mp hi.symm)⟩
  have ku : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hu
  have kv : 1 ≤ (n:ℝ) - S.card := by
    have hr : S.card + Sᶜ.card = n := by simp
    have h₁ := card_pos.mpr hv
    have hm : S.card + 1 ≤ n := by omega
    linarith [show (S.card:ℝ) + 1 ≤ n by exact_mod_cast hm]
  have hc (u v : Fin n) := between h (s := S) (fun z w e => by rw [hS,hS,e]) u v
  have H (u : Fin n) := sum_le_sum (s := univ) (fun v _ => hc u v)
  have hl : quadratic (marker S) ≤ linear a := sum_le_sum fun i _ => H i
  have hb : 2*(n-1:ℝ) ≤ quadratic (marker S) := by
    rw [binary]
    nlinarith [mul_nonneg (sub_nonneg.mpr ku) (sub_nonneg.mpr kv)]
  refine ⟨hb.trans hl,fun he => ?_⟩
  have eq := le_antisymm hl (he.trans hb)
  have hq (u v) : |a u - a v| = |marker S u - marker S v| := by
    have eu := (sum_eq_sum_iff_of_le (fun u _ => H u)).mp eq u (mem_univ _)
    rw [← (sum_eq_sum_iff_of_le (fun v _ => hc u v)).mp eu v (mem_univ _)]
    unfold marker
    split_ifs <;> norm_num
  have ht : ((S.card:ℝ)-1)*(n-S.card-1:ℝ) = 0 := by
    rw [binary] at hl hb
    nlinarith
  rcases mul_eq_zero.mp ht with he|he
  · obtain ⟨p,rfl'⟩ := card_eq_one.mp (show S.card = 1 by exact_mod_cast sub_eq_zero.mp he)
    rw [rfl'] at hq
    exact ⟨p,hq⟩
  have hc' : Sᶜ.card = 1 := by
    have hr : S.card + Sᶜ.card = n := by simp
    have eq' : n = S.card + 1 := by exact_mod_cast (show (n:ℝ) = S.card + 1 by linarith)
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hc'
  refine ⟨p,fun u v => ?_⟩
  rw [hq,← hp]
  simp only [marker,mem_compl]
  split_ifs <;> norm_num

end Spacing
end
end PolarHeat
