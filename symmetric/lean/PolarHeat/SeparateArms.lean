/-
Distance down each arm and its first neighbor are uniquely determined by the vertex.
-/
import PolarHeat.BranchCost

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

theorem lower (hi : i ≤ n) : G.d (p i) ≤ G.d a := by
  induction i with
  | zero => rw [h.start]
  | succ i ih => exact (h.drop i hi).trans (ih (by omega))

theorem away (hi : 0 < i) (hn : i ≤ n) : p i ≠ a := by
  obtain _|j := i
  · omega
  by_cases e : j = 0
  · rw [e,Nat.zero_add,h.first];exact h.adjacent.ne.symm
  have ht := (h.strict j (by omega) hn).trans_le (h.lower (by omega))
  exact fun eq => ht.ne (congrArg G.d eq)

theorem prev (hi : i < n) (ha : G.Adj (p (i+1)) c)
    (hd : G.d (p (i+1)) ≤ G.d c) : c = p i := by
  rcases h.cover (i+1) (by omega) hi c ha with h1|⟨hk,rfl⟩
  · exact h1
  exact ((h.strict (i+1) (by omega) hk).not_ge hd).elim

theorem same (k : G.Arm a c m r) (hi : i ≤ n) (hj : j ≤ m) (e : p i = r j) :
    i = j ∧ (i = 0 ∨ b = c) := by
  induction i generalizing j with
  | zero =>
    rw [h.start] at e
    exact ⟨(show j = 0 from by by_contra nz;exact k.away (by omega) hj e.symm).symm,Or.inl rfl⟩
  | succ i ih =>
    obtain _|j := j
    · rw [k.start] at e
      exact (h.away (by omega) hi e).elim
    have hh : p i = r j := k.prev hj (e ▸ (h.step i hi).flip) (e ▸ h.drop i hi)
    obtain ⟨rfl,hd⟩ := ih (by omega) (by omega) hh
    refine ⟨rfl,Or.inr ?_⟩
    rcases hd with rfl|ht
    · rw [Nat.zero_add,h.first,k.first] at e
      exact e
    exact ht

theorem inj (hi : i ≤ n) (hj : j ≤ n) (e : p i = p j) : i = j := (h.same h hi hj e).1

end Arm

end Graph

end
end PolarHeat.Dynkin
