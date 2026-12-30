/-
The midpoint inequality and the only two coordinate values that attain equality.
-/
import PolarHeat.EdgeComponents
import PolarHeat.SphereMetric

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

variable (p : Periods R L Q)
include p

theorem tight_axis (hz : z ∈ L) (h : ⟪axis R i,z⟫ = ‖part R z i‖^2) :
    part R z i = 0 ∨ part R z i = axis R i := by
  by_cases he : ⟪(R i).a,z⟫ = 1
  · right; rw [part,he,one_smul]
  have hd := p.stronger i hz he
  left
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖part R z i‖]))

theorem pair_mid (h : isolated R i) (hn : j ≠ i) :
    InCell L (mid (axis R i + axis R j)) := by
  refine cell_iff.mpr fun z hz => ?_
  rw [mid,real_inner_smul_left,inner_add_left]
  linarith [p.bound i hz,p.bound j hz,p.pair_bound (h j hn) z]

theorem pair_tie (h : isolated R i) (hn : j ≠ i)
    (hz : Nearest L (mid (axis R i + axis R j)) z) :
    z = part R z i + part R z j ∧
    (part R z i = 0 ∨ part R z i = axis R i) ∧
    (part R z j = 0 ∨ part R z j = axis R j) := by
  have he := ((pair_mid p h hn).nearest_iff hz.1).mp hz
  rw [mid,real_inner_smul_left,inner_add_left] at he
  have hu := p.bound i hz.1
  have hv := p.bound j hz.1
  have hb := p.pair_bound (h _ hn) z
  refine ⟨?_,tight_axis p hz.1 (by linarith),tight_axis p hz.1 (by linarith)⟩
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left,part_orthogonal (h _ hn),
    p.perpendicular,p.perpendicular]
  linarith

end Flips
end
end PolarHeat.Deck
