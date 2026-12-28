/-
The compact ordered alcove of traceless lifts.
-/
import ClassicalGroups.BridgeSolution

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def Alcove (x : Vec n) : Prop := (∑ i, x i = 0) ∧
  ∀ i j, i < j → x i - x j ∈ Set.Icc (0:ℝ) 1
def Inside (x : Vec n) : Prop := ∀ i j, i < j → x i - x j ∈ Set.Ioo (0:ℝ) 1

theorem Alcove.diff (h : Alcove x) (i j : Fin n) : x i - x j ≤ 1 := by
  rcases lt_trichotomy i j with hi|rfl|hi
  · exact (h.2 i j hi).2
  · simp
  linarith [(h.2 j i hi).1]

theorem Alcove.bounds (h : Alcove x) (i : Fin n) : |x i| *(n:ℝ) ≤ n-1 := by
  have hn := Fin.pos i
  have he (y : Vec n) (hy : ∑ j, y j = 0) (hh : ∀ j, y i-y j ≤ 1) :
      y i*(n:ℝ) ≤ n-1 := by
    have hl := sum_le_sum (s := univ.erase i) (fun j _ => hh j)
    rw [← add_le_add_iff_right (y i-y i),sum_erase_add _ _ (mem_univ i),sum_sub_distrib,
      hy,sum_const,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one] at hl
    linarith
  rcases le_total 0 (x i) with hi|hi
  · rw [abs_of_nonneg hi]; exact he x h.1 (h.diff i)
  rw [abs_of_nonpos hi];exact he (-x) (by simp [sum_neg_distrib,h.1])
    (fun j => by simp only [Pi.neg_apply]; linarith [h.diff j i])

theorem Alcove.small (h : Alcove x) (i : Fin n) : |x i| ≤ 1 := by
  have hn := Fin.pos i
  exact le_of_mul_le_mul_right (by linarith [h.bounds i] : |x i| *(n:ℝ) ≤ 1*n)
    (by positivity)

theorem compact (n : ℕ) : IsCompact {x : Vec n | Alcove x} := by
  have hc : IsClosed {x : Vec n | Alcove x} := by
    simp only [Alcove,Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
    exact isClosed_Icc.preimage (show Continuous (fun x : Vec n => x i - x j) by fun_prop)
  exact (isCompact_pi_infinite (ι := Fin n) (s := fun _ => Set.Icc (-1:ℝ) 1)
    (fun _ => isCompact_Icc)).of_isClosed_subset hc
      (fun _ hx i => abs_le.mp (Alcove.small hx i))

theorem Inside.eventual (h : Inside x) : ∀ᶠ y in 𝓝 x, Inside y := by
  simp only [Inside,eventually_all] at *
  exact fun i j he => ((continuous_apply i).sub (continuous_apply j)).continuousAt
    (Ioo_mem_nhds (h i j he).1 (h i j he).2)

def centered (x : Vec n) : Vec n := fun i => x i - (∑ j, x j)/n

theorem center_in (hn : 0 < n) (h : Inside x) : Alcove (centered x) := by
  refine ⟨by simp [centered,sum_sub_distrib,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)],?_⟩
  intro i j hi
  simpa only [centered,sub_sub_sub_cancel_right] using Set.Ioo_subset_Icc_self (h i j hi)
end
end HeatKernel.FirstFoot.Bridge
