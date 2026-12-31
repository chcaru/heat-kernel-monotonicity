/-
Each displayed F4 set on the chosen axes gives the two weighted rows for that same frame.
-/
import PolarHeat.FourLabels

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4
variable {v : Fin 4 → V}

theorem Pattern.family (g : ClassicalType.Chart (n:=3) ρ v) (h : Arrangement R)
    (e : Pattern (roots R) (rescale ρ ∘ v)) :
    ∃ s l : ℝ, ClassicalType.FFamily ρ s l v R := by
  let a := rescale ρ ∘ v
  have ht : Labels (roots R) a (short ++ long) := e
  refine ⟨mult R (combine a shortTop),mult R (combine a longTop),g,
    h.active.mpr ((ht _).mpr ⟨shortTop,List.mem_append_left _ ?_,Or.inl rfl⟩),
    h.active.mpr ((ht _).mpr ⟨longTop,List.mem_append_right _ ?_,Or.inl rfl⟩),?_⟩
  · decide +kernel
  · decide +kernel
  intro z hz
  rw [ht.weighted (axes_basis g) h verified hz,(split _ _).1,(split _ _).2]
  rfl

end F4
end Grid
end
end PolarHeat.Dynkin
