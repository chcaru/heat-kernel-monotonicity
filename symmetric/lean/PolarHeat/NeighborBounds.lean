/-
Local inequalities in the weighted diagram, including the two-neighbor bound.
-/
import PolarHeat.RealizedDiagram

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

def Adj (a b : A) := 0 < G.w a b
open Classical in
def near (a : A) := univ.filter fun b => G.Adj a b

theorem mem : b ∈ G.near a ↔ G.Adj a b := by simp [near]

variable {G}

theorem Adj.flip (h : G.Adj a b) : G.Adj b a := by
  rw [Adj,G.sym];exact h

theorem Adj.ne (h : G.Adj a b) : a ≠ b := by
  rintro rfl
  rw [Adj,G.diag] at h
  norm_num at h

theorem zero (hne : a ≠ b) (h : ¬G.Adj a b) : G.w a b = 0 :=
  le_antisymm (le_of_not_gt h) (G.nonneg hne)

theorem Adj.one (h : G.Adj a b) : 1 ≤ G.w a b := by
  obtain ⟨k,hk⟩ := G.whole h
  have hp : (0:ℝ) < k := by rw [← hk];exact pow_pos h _
  have hp' : 0 < k := by exact_mod_cast hp
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hp'
  unfold Adj at h
  nlinarith

theorem Adj.two (h : G.Adj a b) (hne : G.w a b ≠ 1) : 2 ≤ G.w a b ^ 2 := by
  obtain ⟨k,hk⟩ := G.whole h
  have hp : (1:ℝ) < k := by rw [← hk];nlinarith [lt_of_le_of_ne h.one (Ne.symm hne)]
  have hp' : 1 < k := by exact_mod_cast hp
  rw [hk]
  exact_mod_cast (show 2 ≤ k from hp')

theorem estimate (a : A) (B : Finset A) (h : ∀ b ∈ B, G.Adj a b) :
    ∑ b ∈ B, G.w a b * G.d b < 2 * G.d a := by
  classical
  have hs : B ⊆ univ.erase a := fun b hb => mem_erase.mpr ⟨(h b hb).ne.symm,mem_univ b⟩
  have hl : (∑ b ∈ B, G.w a b * G.d b) ≤ ∑ b ∈ univ.erase a, G.w a b * G.d b :=
    sum_le_sum_of_subset_of_nonneg hs fun b hb _ =>
      mul_nonneg (G.nonneg (mem_erase.mp hb).1.symm) (G.pos _).le
  rw [sum_erase_eq_sub (mem_univ a),G.diag] at hl
  linarith [G.bound a]

theorem Adj.lt (h : G.Adj a b) : G.w a b * G.d b < 2 * G.d a := by
  simpa using (estimate (G := G) a {b} (by simpa))

theorem Adj.lt₂ (h : G.Adj a b) (k : G.Adj a c) (hne : b ≠ c) :
    G.w a b * G.d b + G.w a c * G.d c < 2 * G.d a := by
  classical
  simpa [hne] using (estimate (G := G) a {b,c} (by simp [h,k]))

theorem Adj.lower (h : G.Adj a b) : G.w a b ^ 2 * G.d a < 2 * (G.w a b * G.d b) := by
  have hh := h.flip.lt
  rw [G.sym] at hh
  have e := mul_lt_mul_of_pos_left hh (show 0 < G.w a b from h)
  linarith

end Graph

end
end PolarHeat.Dynkin
