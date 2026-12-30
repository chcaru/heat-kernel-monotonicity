/-
Construction of finite paths from each neighbor of a maximum by strict descent.
-/
import PolarHeat.DiagramBranch

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

structure Arm (a b : A) (n : ℕ) (p : ℕ → A) : Prop where
  length : 0 < n
  start : p 0 = a
  first : p 1 = b
  step : ∀ i, i < n → G.Adj (p i) (p (i+1))
  drop : ∀ i, i < n → G.d (p (i+1)) ≤ G.d (p i)
  strict : ∀ i, 0 < i → i < n → G.d (p (i+1)) < G.d (p i)
  unit : ∀ i, 0 < i → i < n → G.w (p i) (p (i+1)) = 1
  cover : ∀ i, 0 < i → i ≤ n → ∀ v, G.Adj (p i) v →
    v = p (i-1) ∨ i < n ∧ v = p (i+1)

variable {G} {n m i j : ℕ} {p r : ℕ → A}

theorem Adj.build {a b : A} (h : G.Adj a b) (hd : G.d b ≤ G.d a) :
    ∃ n p, G.Arm a b n p := by
  classical
  by_cases he : ∃ c, G.Adj b c ∧ a ≠ c
  · obtain ⟨c,k,hn⟩ := he
    obtain ⟨hc,hu⟩ := h.forward hd k hn
    obtain ⟨n,p,H⟩ := k.build hc.le
    let r : ℕ → A := fun i => Nat.casesOn i a p
    have ep : r 1 = b := H.start
    have ec : r 2 = c := H.first
    refine ⟨n+1,r,⟨by omega,rfl,ep,?_,?_,?_,?_,?_⟩⟩
    · rintro (_|i) hi
      · change G.Adj a (r 1); rwa [ep]
      exact H.step i (by omega)
    · rintro (_|i) hi
      · change G.d (r 1) ≤ G.d a; rwa [ep]
      exact H.drop i (by omega)
    · rintro (_|(_|i)) hi hi'
      · omega
      · norm_num only [Nat.zero_add,Nat.reduceAdd,ep,ec];exact hc
      exact H.strict (i+1) (by omega) (by omega)
    · rintro (_|(_|i)) hi hi'
      · omega
      · norm_num only [Nat.zero_add,Nat.reduceAdd,ep,ec];exact hu
      exact H.unit (i+1) (by omega) (by omega)
    rintro (_|(_|i)) hi hi' v hv
    · omega
    · norm_num only [Nat.zero_add,ep] at hv
      by_cases ha : a = v
      · exact Or.inl ha.symm
      exact Or.inr ⟨Nat.succ_lt_succ H.length,(h.unique hd hv ha k hn).trans ec.symm⟩
    simpa only [r,Nat.add_sub_cancel,Nat.succ_lt_succ_iff] using H.cover (i+1) (by omega) (by omega) v hv
  let p : ℕ → A := fun i => if i = 0 then a else b
  refine ⟨1,p,by norm_num,rfl,rfl,?_,?_,by intros;omega,by intros;omega,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hd
  intro i hi hi' v hv
  obtain rfl : i = 1 := by omega
  exact Or.inl (show v = a from Classical.byContradiction fun e => he ⟨v,hv,Ne.symm e⟩)
termination_by #(univ.filter fun x => G.d x < G.d b)
decreasing_by
  apply Finset.card_lt_card
  refine ⟨fun v hv => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hv).2 hc⟩,?_⟩
  exact fun el => (lt_irrefl (G.d c)) (mem_filter.mp (el (mem_filter.mpr ⟨mem_univ _,hc⟩))).2

end Graph

end
end PolarHeat.Dynkin
