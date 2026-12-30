/-
Branch lengths at trivalent vertices. Only the D and E alternatives survive.
-/
import PolarHeat.MultipleEdge

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

variable {G}

theorem Adj.pair (h : G.Adj a b) (k : G.Adj a c) (hn : b ≠ c) (he : G.w a b ≠ 1) :
    G.w a b ^ 2 = 2 := by
  classical
  have hs : G.w a b ^ 2 + G.w a c ^ 2 < 4 := by
    simpa [hn] using squares (G := G) a {b,c} (by simp [h,k])
  exact (h.cases.resolve_left he).resolve_right (by nlinarith [k.one])

theorem Adj.triad (h : G.Adj a b) (k : G.Adj a c) (l : G.Adj a d)
    (h1 : b ≠ c) (h2 : b ≠ d) (h3 : c ≠ d) : G.w a b = 1 := by
  classical
  have hs : G.w a b ^ 2 + (G.w a c ^ 2 + G.w a d ^ 2) < 4 := by
    simpa [h1,h2,h3] using squares (G := G) a {b,c,d} (by simp [h,k,l])
  by_contra ne
  nlinarith [k.one,l.one,h.two ne]

def part (n : ℕ) : ℝ := (n:ℝ) / (n+1:ℝ)

theorem part_mono : Monotone part := by
  intro i j hij
  rw [part,part,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (i:ℝ) ≤ j by exact_mod_cast hij]

theorem fork_lengths {n m l : ℕ} (hn : 0 < n) (hs : n ≤ m) (ht : m ≤ l)
    (h : part n + (part m + part l) < 2) : n = 1 ∧ (m = 1 ∨ m = 2 ∧ l ≤ 4) := by
  have h2 : n = 1 := by
    by_contra ne
    have h' := part_mono (show 2 ≤ n by omega)
    norm_num [part] at h'
    have e : (2:ℝ)/3 ≤ part n := h'
    linarith [part_mono hs,part_mono ht]
  refine ⟨h2,?_⟩
  have he : part n = 1/2 := by norm_num [part,h2]
  have hm : m ≤ 2 := by
    by_contra! h3
    have e : (3:ℝ)/4 ≤ part m := by
      calc
        _ = part 3 := by norm_num [part]
        _ ≤ _ := part_mono h3
    linarith [part_mono ht]
  by_cases h1 : m = 1
  · exact Or.inl h1
  have h3 : m = 2 := by omega
  refine Or.inr ⟨h3,?_⟩
  by_contra! h5
  have hl : (5:ℝ)/6 ≤ part l := by
    calc
      _ = part 5 := by norm_num [part]
      _ ≤ _ := part_mono h5
  linarith [show part m = 2/3 by norm_num [part,h3]]

end Graph

end
end PolarHeat.Dynkin
