/-
Sorting and bounding all three branches at a trivalent maximum.
-/
import PolarHeat.ForkLengths

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

variable {G}

variable {n m l : ℕ} {p r t : ℕ → A}

theorem triple_cost (h : G.Arm a b n p) (k : G.Arm a c m r) (u : G.Arm a d l t)
    (h1 : b ≠ c) (h2 : b ≠ d) (h3 : c ≠ d) (hs : n ≤ m) (ht : m ≤ l) :
    G.w a b = 1 ∧ G.w a c = 1 ∧ G.w a d = 1 ∧ n = 1 ∧ (m = 1 ∨ m = 2 ∧ l ≤ 4) := by
  classical
  have hb := h.adjacent.triad k.adjacent u.adjacent h1 h2 h3
  have hc := k.adjacent.triad h.adjacent u.adjacent h1.symm h3 h2
  have hd := u.adjacent.triad h.adjacent k.adjacent h2.symm h3.symm h1
  refine ⟨hb,hc,hd,fork_lengths h.length hs ht ?_⟩
  have he := estimate (G := G) a {b,c,d} (by simp [h.adjacent,k.adjacent,u.adjacent])
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2,h3,or_self,not_false_eq_true,
    sum_singleton] at he
  have hj := (add_lt_add h.cost (add_lt_add k.cost u.cost)).trans he
  rw [hb,hc,hd] at hj
  simp only [one_pow,one_mul] at hj
  apply lt_of_mul_lt_mul_right _ (G.pos a).le
  rw [add_mul,add_mul]
  exact hj

omit [Fintype A] in
theorem sort_three (f : A → ℕ) {B : Finset A} (h : #B = 3) [DecidableEq A] :
    ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ B = {b,c,d} ∧ f b ≤ f c ∧ f c ≤ f d := by
  obtain ⟨b,hb,hmin⟩ := exists_min_image B f (card_pos.mp (by omega))
  obtain ⟨c,d,hn,he⟩ := card_eq_two.mp (show #(B.erase b) = 2 by rw [card_erase_of_mem hb,h])
  have hc := mem_erase.mp (show c ∈ B.erase b by rw [he];simp)
  have hd := mem_erase.mp (show d ∈ B.erase b by rw [he];simp)
  have he' : B = {b,c,d} := by rw [← he,insert_erase hb]
  rcases le_total (f c) (f d) with h1|h1
  · exact ⟨b,c,d,hc.1.symm,hd.1.symm,hn,he',hmin _ hc.2,h1⟩
  exact ⟨b,d,c,hd.1.symm,hc.1.symm,hn.symm,he'.trans (by rw [Finset.pair_comm c]),hmin _ hd.2,h1⟩

end Graph

end
end PolarHeat.Dynkin
