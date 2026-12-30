/-
Limits on branch lengths at a double or triple edge, including the middle double edge of F4.
-/
import PolarHeat.SeparateArms

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

variable {G}

variable {n m i j : ℕ} {p r : ℕ → A}
namespace Arm
variable (h : G.Arm a b n p)
include h

theorem small (hs : G.w a b ^ 2 = 2) : n ≤ 2 := by
  have he := h.slope
  have hm := h.drop 0 h.length
  rw [Nat.zero_add,h.first,h.start] at hm
  have ht : G.w a b * n < (n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ (G.pos a).le
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)+1 by positivity)]
  by_contra! hn
  have hk : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (4:ℝ)/3 ≤ G.w a b := by nlinarith [h.adjacent.one]
  nlinarith

theorem triple (hs : G.w a b ^ 2 = 3) : n = 1 := by
  have he := h.slope
  have hm := h.drop 0 h.length
  rw [Nat.zero_add,h.first,h.start] at hm
  have ht : G.w a b * n < (n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ (G.pos a).le
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)+1 by positivity)]
  have hn := h.length
  by_contra ne
  have hk : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hh : (3:ℝ)/2 ≤ G.w a b := by nlinarith [h.adjacent.one]
  nlinarith

theorem compare (k : G.Arm a c m r) (hne : b ≠ c) : G.w a b ^ 2 * n / ((n:ℝ)+1) +
    G.w a c ^ 2 * m / ((m:ℝ)+1) < 2 := by
  apply lt_of_mul_lt_mul_right _ (G.pos a).le
  rw [add_mul]
  exact (add_lt_add h.cost k.cost).trans (h.adjacent.lt₂ k.adjacent hne)

theorem double (k : G.Arm a c m r) (hne : b ≠ c) (hs : G.w a b ^ 2 = 2) :
    G.w a c = 1 ∧ (n = 1 ∨ n = 2 ∧ m = 1) := by
  have hc := h.compare k hne
  rw [hs] at hc
  have hn := h.length
  have hm := k.length
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : G.w a c = 1 := by
    by_contra he
    have h1 : 1 ≤ 2 * (n:ℝ) / (n+1:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h2 : 1 ≤ G.w a c ^ 2 * m / ((m:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right (k.adjacent.two he) (Nat.cast_nonneg (α := ℝ) m)])
    linarith
  refine ⟨hu,?_⟩
  rw [hu] at hc
  rcases (show n = 1 ∨ n = 2 by have := h.small hs; omega) with h1|h2
  · exact Or.inl h1
  refine Or.inr ⟨h2,?_⟩
  rw [h2] at hc
  norm_num at hc
  field_simp at hc
  have : (m:ℝ) < 2 := by linarith
  have : m < 2 := by exact_mod_cast this
  omega

end Arm

end Graph

end
end PolarHeat.Dynkin
