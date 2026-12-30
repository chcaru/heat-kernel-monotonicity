/-
A double edge at the end, reversing the two-vertex case when necessary.
-/
import PolarHeat.TerminalScale

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Terminal
open Signed

theorem cartan (f : Frame R q) (t : Tie R) (h : Chain R q n v) (hp : 0 < n)
    (ht : Exhausts R q n v) (he : Edge (v 0) (v 1) 2)
    (hu : ∀ i, 0 < i → i < n → Bond (v i) (v (i+1)) 1) : Nonempty (Cartan R) := by
  obtain _|k := n
  · omega
  let w := fun i => v (i+1)
  have hs : End R q (v 0) k w := by
    refine ⟨⟨⟨fun i hi => h.vertex _ (by omega),?_⟩,?_⟩,h.vertex _ (by omega),?_,?_⟩
    · intro i j hij hj
      exact h.skip (i+1) (j+1) (by omega) (by omega)
    · intro i hi
      exact hu (i+1) (by omega) (by omega)
    · intro i hi hi'
      exact h.skip 0 (i+1) (by omega) (by omega)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := ht _ hx
    cases i with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,by omega,rfl⟩
  rcases he with he|he
  · by_cases hk : 0 < k
    · exact long hs f t he hk
    obtain rfl : k = 0 := by omega
    have hd : End R q (v 1) 0 v := by
      refine ⟨⟨⟨fun i hi => h.vertex _ (by omega),by intros;omega⟩,by intros;omega⟩,
        h.vertex 1 (by omega),by intros;omega,?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := ht _ hx
      interval_cases i
      · exact Or.inr ⟨0,le_rfl,rfl⟩
      exact Or.inl rfl
    exact short hd f t he
  exact short hs f t he

end Terminal

end
end PolarHeat.Dynkin
