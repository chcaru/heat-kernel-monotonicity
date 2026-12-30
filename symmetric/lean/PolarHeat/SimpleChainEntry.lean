/-
Every nontrivial simply laced path gives a Cartan entry, including the A2 convention.
-/
import PolarHeat.SimplexEntry
import PolarHeat.TriangleEntry

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n m l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Plain
variable (h : Plain R q n v) (f : Frame R q)
include h f

theorem cartan (hn : 0 < n) (ht : Exhausts R q n v) : Nonempty (Cartan R) := by
  by_cases he : n = 1
  · subst n
    exact Grid.rank_two f h.toChain ht (Or.inl (h.unit 0 hn))
  let ρ := ‖v 0‖^2/2
  obtain ⟨x,hx⟩ := h.simplex f (ρ := ρ) (by unfold ρ;ring)
  let p := Shifted (n := n) v x
  have hp : Equiaxial ρ (1/((n+2:ℕ):ℝ)) p := ⟨hx.pos,hx.gram⟩
  have hm := f.active.mpr (h.vertex 0 (by omega)).1.1
  apply hx.family (R := R) (by omega) (all_space f x ht) _ hm
    (fun _ _ e => (h.steps f hp).all f.toSystem hm e)
  have hs (a) (ha : a ∈ base R q) : ∃ i j, i ≠ j ∧ a = p i-p j := by
    obtain ⟨i,hi,rfl⟩ := ht a ha
    exact ⟨⟨i+1,by omega⟩,⟨i,by omega⟩,fun he => Nat.succ_ne_self i (congrArg Fin.val he),
      (shifted_diff _ _ _ _).symm⟩
  refine fun z hz => hp.generated f hs ?_ hz
  intro a ha
  obtain ⟨i,hi,rfl⟩ := ht _ ha
  exact h.reduced f hn hi

end Plain

end
end PolarHeat.Dynkin
