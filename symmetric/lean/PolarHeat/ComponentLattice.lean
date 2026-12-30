/-
The periods of a whole connected sphere component without single flips are exactly the parity lattice.
-/
import PolarHeat.ComponentChart
import PolarHeat.SignedDuality

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

open ClassicalType
variable [Fintype ι] {n : ℕ} (e : Fin (n+1) ≃ ι) (p : Periods R L Q)
    (hi : isolated R i) (hc : ∀ j, Together R L i j)
include p hi hc

omit [Fintype ι] in
theorem lattice (h : curved R = ⊤) (hs : axis R i ∉ L) :
    L = even (axis R ∘ e) := by
  have hlo : even (axis R ∘ e) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,k,rfl⟩
    change axis R (e j) + axis R (e k) ∈ L
    rcases ((hc (e j)).symm.trans (hc (e k))).adjacent p with he|he
    · rw [he,← two_zsmul]
      exact twice p _
    exact he.flip
  refine le_antisymm (fun x hx => ?_) hlo
  have hv : x ∈ cube (axis R ∘ e) := by
    apply (chart e p hi hc h).cube_of
    intro j
    rw [entry,Function.comp_apply,dual_axis p hi hc]
    exact p.integral _ hx _
  rw [cube_eq _ (e.symm i)] at hv
  apply (parity (double_mem _ (e.symm i)) hv).resolve_right
  intro hw
  have hu := L.sub_mem hx (hlo hw)
  rw [sub_sub_cancel,Function.comp_apply,e.apply_symm_apply] at hu
  exact hs hu

end Flips
end
end PolarHeat.Deck
