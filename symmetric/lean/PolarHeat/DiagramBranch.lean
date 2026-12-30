/-
Degree at most three. After a nonincreasing edge at most one simple edge continues, with strict descent.
-/
import PolarHeat.NeighborBounds

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

variable {G}

theorem squares (a : A) (B : Finset A) (h : ∀ b ∈ B, G.Adj a b) :
    ∑ b ∈ B, G.w a b ^ 2 < 4 := by
  apply lt_of_mul_lt_mul_right _ (G.pos a).le
  rw [sum_mul]
  have e : (∑ b ∈ B, G.w a b ^ 2 * G.d a) ≤ ∑ b ∈ B, 2 * (G.w a b * G.d b) :=
    sum_le_sum fun b hb => (h b hb).lower.le
  rw [← mul_sum] at e
  linarith [estimate a B h]

theorem Adj.cases (h : G.Adj a b) :
    G.w a b = 1 ∨ G.w a b ^ 2 = 2 ∨ G.w a b ^ 2 = 3 := by
  by_cases h1 : G.w a b = 1
  · exact Or.inl h1
  have e : G.w a b ^ 2 < 4 := by simpa using squares (G := G) a {b} (by simpa)
  obtain ⟨k,hk⟩ := G.whole h
  have hk2 := h.two h1
  rw [hk] at e hk2 ⊢
  have k2 : 2 ≤ k := by exact_mod_cast hk2
  have k4 : k < 4 := by exact_mod_cast e
  rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl <;> norm_num

theorem degree (G : Graph A) (a : A) : #(G.near a) ≤ 3 := by
  have h : ∀ b ∈ G.near a, G.Adj a b := fun _ hb => G.mem.mp hb
  have e : (∑ _ ∈ G.near a, (1:ℝ)) ≤ ∑ b ∈ G.near a, G.w a b ^ 2 :=
    sum_le_sum fun b hb => by nlinarith [(h b hb).one]
  have ht := e.trans_lt (squares a _ h)
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  have : #(G.near a) < 4 := by exact_mod_cast ht
  omega

theorem Adj.ge (h : G.Adj a b) : G.d b ≤ G.w a b * G.d b := by
  simpa using mul_le_mul_of_nonneg_right h.one (G.pos b).le

theorem Adj.forward (h : G.Adj a b) (hd : G.d b ≤ G.d a) (k : G.Adj b c) (hn : a ≠ c) :
    G.d c < G.d b ∧ G.w b c = 1 := by
  have ht := h.flip.lt₂ k hn
  have he := h.flip.ge
  refine ⟨by linarith [k.ge],?_⟩
  by_contra ne
  linarith [k.lower,mul_le_mul_of_nonneg_right (k.two ne) (G.pos b).le]

theorem Adj.unique (h : G.Adj a b) (hd : G.d b ≤ G.d a)
    (k : G.Adj b c) (hn : a ≠ c) (l : G.Adj b d) (hm : a ≠ d) : c = d := by
  classical
  by_contra ne
  have ht : G.w b a * G.d a + (G.w b c * G.d c + G.w b d * G.d d) < 2 * G.d b := by
    simpa [hn,hm,ne] using estimate (G := G) b {a,c,d} (by simp [h.flip,k,l])
  have hc := k.lower
  have he := l.lower
  rw [(h.forward hd k hn).2] at hc ht
  rw [(h.forward hd l hm).2] at he ht
  linarith [h.flip.ge]

end Graph

end
end PolarHeat.Dynkin
