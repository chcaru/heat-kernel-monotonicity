/-
Ordered pair sums for integral coordinate gaps.
-/
import PolarHeat.SpectralMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



namespace Spacing

variable {n : ℕ} {a b : Fin n → ℝ} {s : Finset (Fin n)} {i j : Fin n}


def quadratic (a : Fin n → ℝ) := ∑ i, ∑ j, (a i - a j)^2
def linear (a : Fin n → ℝ) := ∑ i, ∑ j, |a i - a j|
def marker (s : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ s then 1 else 0

lemma expansion (a : Fin n → ℝ) : quadratic a =
    2*n*(∑ i,a i ^ 2) - 2*(∑ i,a i)^2 := by
  simp only [quadratic,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

lemma binary (s : Finset (Fin n)) : quadratic (marker s) = 2*s.card*(n-s.card:ℝ) := by
  have he (i) : marker s i ^ 2 = marker s i := by unfold marker;split <;> norm_num
  have hs : ∑ i, marker s i = s.card := by simp [marker]
  simp_rw [expansion,he,hs]
  ring

lemma integer_gap {a b : ℝ} (h : ∃ z : ℤ, a - b = z) (hn : a ≠ b) : 1 ≤ |a-b| := by
  obtain ⟨z,hz⟩ := h
  have hh : (z:ℝ) ≠ 0 := hz ▸ sub_ne_zero.mpr hn
  have hu : z ≠ 0 := by exact_mod_cast hh
  rw [hz];exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hu;omega)

def Integral (a : Fin n → ℝ) := ∀ i j, ∃ z : ℤ, a i - a j = z

lemma compare (h : Integral a) : linear a ≤ quadratic a := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases e : a i = a j
  · simp [e]
  exact (le_self_pow₀ (integer_gap (h i j) e) (by decide : 2 ≠ 0)).trans_eq (sq_abs _)

lemma between (h : Integral a) (hs : ∀ i j, a i = a j → (i ∈ s ↔ j ∈ s)) (i j : Fin n) :
    (marker s i - marker s j)^2 ≤ |a i - a j| := by
  by_cases e : a i = a j
  · simp [marker,hs i j e,e]
  apply le_trans _ (integer_gap (h i j) e)
  unfold marker
  split_ifs <;> norm_num

end Spacing
end
end PolarHeat
