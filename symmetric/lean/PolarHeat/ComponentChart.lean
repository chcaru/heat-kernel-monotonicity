/-
The roots of one sphere component are the reciprocal axes of a scaled orthogonal frame.
-/
import PolarHeat.EdgeComponents
import PolarHeat.DiagonalPair
import PolarHeat.SignedWeights
import PolarHeat.SectorGeometry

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
theorem dual_axis (j : ι) :
    rescale (‖axis R i‖^2) (axis R j) = (R j).a := by
  rw [((hc j).component p hi).2.1,rescale_axis p j]

omit [Fintype ι] in
theorem chart (h : curved R = ⊤) :
    ClassicalType.Chart (‖axis R i‖^2) (axis R ∘ e) := by
  refine ⟨⟨⟨?_,?_⟩,fun j => ((hc (e j)).component p hi).2.1.symm⟩,?_⟩
  · intro j
    rw [Function.comp_apply,p.length]
    exact inv_pos.mpr (p.pos_sq _)
  · intro j k hj
    have he := ((hc (e j)).component p hi).1 (e k) (fun eq => hj (e.injective eq).symm)
    simp [axis,real_inner_smul_left,real_inner_smul_right,he]
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change (R j).a ∈ space (axis R ∘ e)
  rw [← dual_axis p hi hc j]
  apply Submodule.smul_mem
  simpa using space_mem (axis R ∘ e) (e.symm j)

end Flips
end
end PolarHeat.Deck
