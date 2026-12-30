/-
Weights and exhaustion for a numbered simple or multiple chain.
-/
import PolarHeat.DiagramSpine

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

theorem initial {i} (hi : i < n) : G.w (p i) (p (i+1)) = if i = 0 then G.w a b else 1 := by
  by_cases hi' : i = 0
  · simp [hi',h.start,h.first]
  rw [if_neg hi',h.unit i (by omega) hi]

theorem weight (k : G.Arm a c m r) (hu : G.w a c = 1) (hi : i < n+m) :
    G.w (paste n p r i) (paste n p r (i+1)) = if i+1 = n then G.w a b else 1 := by
  by_cases e : i < n
  · rw [left p r e.le,left p r e,G.sym,show n-i = n-(i+1)+1 by omega,
      h.initial (by omega)]
    split_ifs <;> first | rfl | omega
  rw [h.right k (by omega),h.right k (by omega),show i+1-n = i-n+1 by omega,
    k.initial (by omega),hu,ite_self,if_neg (by omega)]

theorem lone (he : ∀ x, G.Adj a x → x = b) (v) : ∃ i ≤ n, p i = v := by
  refine Graph.cover (G := G) (a := a) (fun x => ∃ i ≤ n, p i = x)
    ⟨0,by omega,h.start⟩ ?_ v
  intro x hx
  obtain rfl := he x hx
  exact ⟨n,p,h,fun i hi => ⟨i,hi,rfl⟩⟩

theorem whole (k : G.Arm a c m r) {P : A → Prop} (hs : ∀ i ≤ n+m, P (paste n p r i))
    (v : A) (he : v = b ∨ v = c) :
    ∃ l u, G.Arm a v l u ∧ ∀ i ≤ l, P (u i) := by
  rcases he with rfl|rfl
  · refine ⟨n,p,h,?_⟩
    intro i hi
    have hh := hs (n-i) (by omega)
    rwa [left p r (by omega),show n-(n-i) = i by omega] at hh
  refine ⟨m,r,k,?_⟩
  intro i hi
  have hh := hs (i+n) (by omega)
  rwa [h.right k (by omega),Nat.add_sub_cancel] at hh

theorem path (k : G.Arm a c m r) (he : ∀ x, G.Adj a x → x = b ∨ x = c) (v) :
    ∃ i ≤ n+m, paste n p r i = v := by
  refine Graph.cover (G := G) (a := a) (fun x => ∃ i ≤ n+m, paste n p r i = x)
    ⟨n,by omega,by simp [paste,h.start]⟩ ?_ v
  intro x hx
  exact h.whole k (P := fun x => ∃ i ≤ n+m, paste n p r i = x) (fun i hi => ⟨i,hi,rfl⟩) x (he x hx)

end Arm

end Graph

end
end PolarHeat.Dynkin
