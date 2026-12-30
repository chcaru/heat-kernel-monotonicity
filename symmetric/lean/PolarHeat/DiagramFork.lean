/-
Index a simply laced fork by a spine and one extra leaf.
-/
import PolarHeat.SpineIndex

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

def Entire (n : ℕ) (p : ℕ → A) := ∀ x, ∃ i ≤ n, p i = x

structure Fork (m l : ℕ) (p : ℕ → A) (b : A) : Prop extends G.Spine (m+l) p where
  unit : ∀ i, i < m+l → G.w (p i) (p (i+1)) = 1
  side : ∀ i, i ≤ m+l → G.w b (p i) = if i = m then 1 else 0
  full : ∀ x, x = b ∨ ∃ i ≤ m+l, p i = x

variable {G} {m l : ℕ} {p r t : ℕ → A}

theorem Arm.fork (h : G.Arm a b 1 p) (k : G.Arm a c m r) (u : G.Arm a d l t)
    (h1 : b ≠ c) (h2 : b ≠ d) (h3 : c ≠ d) (he : ∀ x, G.Adj a x → x = b ∨ x = c ∨ x = d)
    (eb : G.w a b = 1) (ec : G.w a c = 1) (ed : G.w a d = 1) :
    G.Fork m l (paste m r t) b := by
  refine ⟨k.join u h3,?_,?_,?_⟩
  · intro i hi
    rw [k.weight u ed hi,ec,ite_self]
  · intro i hi
    split
    · subst i
      rw [Arm.left _ _ le_rfl,Nat.sub_self,k.start,G.sym,eb]
    rename_i hn
    rw [← h.first]
    rcases lt_or_gt_of_ne hn with h'|h'
    · rw [Arm.left _ _ h'.le]
      exact h.cross k h1 (by omega) (by omega) (by omega) (by omega)
    rw [k.right u h'.le]
    exact h.cross u h2 (by omega) (by omega) (by omega) (by omega)
  let P := fun x => x = b ∨ ∃ i ≤ m+l, paste m r t i = x
  have ha : P a := Or.inr ⟨m,by omega,by simp [paste,k.start]⟩
  refine Graph.cover (G := G) P ha ?_
  intro x hx
  rcases he x hx with rfl|hv
  · refine ⟨1,p,h,?_⟩
    intro i hi
    interval_cases i
    · rw [h.start];exact ha
    exact Or.inl h.first
  exact k.whole u (P := P) (fun i hi => Or.inr ⟨i,hi,rfl⟩) x hv

end Graph

end
end PolarHeat.Dynkin
