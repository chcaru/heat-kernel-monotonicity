/-
Arms have no other incident edges and their union exhausts the connected graph.
-/
import PolarHeat.DiagramShape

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

theorem skip (hi : i + 1 < j) (hj : j ≤ n) : G.w (p i) (p j) = 0 := by
  apply zero (fun e => by have := h.inj (i := i) (j := j) (by omega) hj e; omega)
  intro e
  rcases h.cover j (by omega) hj _ e.flip with hv|⟨ht,hv⟩
  · have := h.inj (by omega) (by omega) hv
    omega
  have := h.inj (by omega) ht hv
  omega

theorem cross (k : G.Arm a c m r) (hne : b ≠ c) (hi : 0 < i) (hn : i ≤ n)
    (hj : 0 < j) (hm : j ≤ m) : G.w (p i) (r j) = 0 := by
  apply zero (fun e => hne ((h.same k hn hm e).2.resolve_left hi.ne'))
  intro e
  rcases h.cover i hi hn _ e with he|⟨ht,he⟩
  · exact hne.symm ((k.same h hm (by omega) he).2.resolve_left hj.ne')
  exact hne.symm ((k.same h hm ht he).2.resolve_left hj.ne')
end Arm

theorem cover (P : A → Prop) (ha : P a)
    (hs : ∀ b, G.Adj a b → ∃ n p, G.Arm a b n p ∧ ∀ i, i ≤ n → P (p i)) : ∀ v, P v := by
  let Q := fun v => v = a ∨ ∃ b n p, G.Arm a b n p ∧ (∀ i, i ≤ n → P (p i)) ∧
    ∃ i, 0 < i ∧ i ≤ n ∧ v = p i
  have hall : ∀ v, Q v := by
    apply G.joined Q ⟨a,Or.inl rfl⟩
    rintro _ (rfl|⟨b,n,p,h,hp,i,hi,hi',rfl⟩) v hv
    · obtain ⟨n,p,h,hp⟩ := hs v hv
      exact Or.inr ⟨v,n,p,h,hp,1,by omega,h.length,h.first.symm⟩
    rcases h.cover i hi hi' v hv with rfl|⟨hj,rfl⟩
    · by_cases he : i-1 = 0
      · exact Or.inl (by rw [he,h.start])
      exact Or.inr ⟨b,n,p,h,hp,i-1,by omega,by omega,rfl⟩
    exact Or.inr ⟨b,n,p,h,hp,i+1,by omega,hj,rfl⟩
  intro v
  rcases hall v with rfl|⟨b,n,p,h,hp,i,_,hn,rfl⟩
  · exact ha
  exact hp i hn

end Graph

end
end PolarHeat.Dynkin
