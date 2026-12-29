/-
The centered coordinates of the shortest integral differences, for arbitrary rank.
-/
import PolarHeat.OneCoordinate

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



namespace Spacing

variable {n : ℕ} {a b : Fin n → ℝ} {s : Finset (Fin n)} {i j : Fin n}


def spike (i : Fin n) (j : Fin n) : ℝ := (if i = j then 1 else 0) - 1/n

lemma centered (hn : 0 < n) (hs : ∑ i,a i = 0) (h : ∀ u v,
    |a u - a v| = |marker {i} u - marker {i} v|) (hj : i ≠ j) :
    a = spike i ∨ a = -spike i := by
  have eh (u) : a u = (if i = u then a i - a j else 0) + a j := by
    by_cases he : i = u
    · simp [he]
    have hh := h u j
    rw [if_neg he,zero_add]
    exact sub_eq_zero.mp (abs_eq_zero.mp (by simpa [marker,Ne.symm he,Ne.symm hj] using hh))
  have h₀ := h i j
  simp [marker,Ne.symm hj] at h₀
  have hsum : (a i - a j) + n*a j = 0 := by
    conv_rhs => rw [← hs]
    rw [sum_congr (s₂ := univ) rfl (fun u _ => eh u)]
    simp [sum_add_distrib]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : a j = -(a i - a j)/n := (eq_div_iff hp.ne').mpr (by linarith)
  rcases eq_or_eq_neg_of_abs_eq (show |a i-a j| = |(1:ℝ)| by simpa using h₀) with h₁|h₁
  · left
    ext1 u
    rw [eh,spike]
    conv_lhs => rhs;rw [ha]
    rw [h₁]
    split_ifs <;> ring
  right
  ext1 u
  rw [eh,Pi.neg_apply,spike]
  conv_lhs => rhs;rw [ha]
  rw [h₁]
  split_ifs <;> ring

lemma summary (h : Integral a) (hs : ∑ i,a i = 0) (hi : a i ≠ a j) :
    2*(n-1:ℝ) ≤ linear a ∧ (quadratic a ≤ 2*(n-1:ℝ) → ∃ p, a = spike p ∨ a = -spike p) := by
  obtain ⟨h₁,h₂⟩ := boundary h hi
  refine ⟨h₁,fun hq => ?_⟩
  obtain ⟨p,hp⟩ := h₂ ((compare h).trans hq)
  refine ⟨p,?_⟩
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_cases e : p = i
  · exact centered hn hs hp (j := j) (by rintro rfl; exact hi (by rw [e]))
  exact centered hn hs hp e

end Spacing
end
end PolarHeat
