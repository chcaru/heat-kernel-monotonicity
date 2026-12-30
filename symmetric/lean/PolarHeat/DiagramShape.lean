/-
Exhaust the connected diagrams by the degree of a maximum vertex.
-/
import PolarHeat.TrivalentCenter

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

/-- The connected diagrams centered at a maximum, before choosing a direction
in which to number each chain. -/
inductive Shape : Prop
  | point (a : A) (all : ∀ x, x = a)
  | ray {a b n p} (h : G.Arm a b n p)
      (endpt : ∀ x, G.Adj a x → x = b)
      (kind : G.w a b = 1 ∨ G.w a b ^ 2 = 2 ∧ n ≤ 2 ∨ G.w a b ^ 2 = 3 ∧ n = 1)
  | chain {a b c n m p r} (h : G.Arm a b n p) (k : G.Arm a c m r)
      (hne : b ≠ c) (endpt : ∀ x, G.Adj a x → x = b ∨ x = c)
      (unit : G.w a c = 1) (kind : G.w a b = 1 ∨ G.w a b ^ 2 = 2 ∧ (n = 1 ∨ n = 2 ∧ m = 1))
  | fork {a b c d n m l p r t} (h : G.Arm a b n p) (k : G.Arm a c m r) (u : G.Arm a d l t)
      (hne : b ≠ c) (hne' : b ≠ d) (hne'' : c ≠ d)
      (endpt : ∀ x, G.Adj a x → x = b ∨ x = c ∨ x = d)
      (unit : G.w a b = 1) (unit' : G.w a c = 1) (unit'' : G.w a d = 1)
      (short : n = 1) (kind : m = 1 ∨ m = 2 ∧ 2 ≤ l ∧ l ≤ 4)

theorem shape [Nonempty A] : G.Shape := by
  classical
  obtain ⟨a,_,ha⟩ := exists_max_image univ G.d univ_nonempty
  choose! n p h using fun b (hb : G.Adj a b) => hb.build (ha b (mem_univ b))
  have hd := G.degree a
  interval_cases he : #(G.near a)
  · have h0 : G.near a = ∅ := card_eq_zero.mp he
    refine .point a (G.joined (fun x => x = a) ⟨a,rfl⟩ ?_)
    rintro _ rfl y hy
    have h1 := G.mem.mpr hy
    simp [h0] at h1
  · obtain ⟨b,hb⟩ := card_eq_one.mp he
    have k := h b (by rw [← G.mem,hb];simp)
    refine .ray k (by simp [← G.mem,hb]) ?_
    rcases k.adjacent.cases with h1|h2|h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2,k.small h2⟩)
    exact Or.inr (Or.inr ⟨h3,k.triple h3⟩)
  · obtain ⟨b,c,hne,hb⟩ := card_eq_two.mp he
    have k := h b (by rw [← G.mem,hb];simp)
    have u := h c (by rw [← G.mem,hb];simp)
    by_cases hc : G.w a c = 1
    · refine .chain k u hne (by simp [← G.mem,hb]) hc ?_
      by_cases eb : G.w a b = 1
      · exact Or.inl eb
      have h2 := k.adjacent.pair u.adjacent hne eb
      exact Or.inr ⟨h2,(k.double u hne h2).2⟩
    have h2 := u.adjacent.pair k.adjacent hne.symm hc
    obtain ⟨hu,hl⟩ := u.double k hne.symm h2
    exact .chain u k hne.symm (by simp [← G.mem,hb,or_comm]) hu (Or.inr ⟨h2,hl⟩)
  obtain ⟨b,c,d,h1,h2,h3,hb,hs,ht⟩ := sort_three n he
  have k := h b (by rw [← G.mem,hb];simp)
  have u := h c (by rw [← G.mem,hb];simp)
  have v := h d (by rw [← G.mem,hb];simp)
  obtain ⟨eb,ec,ed,en,em⟩ := triple_cost k u v h1 h2 h3 hs ht
  exact .fork k u v h1 h2 h3 (by simp [← G.mem,hb]) eb ec ed en (by omega)

end Graph

end
end PolarHeat.Dynkin
