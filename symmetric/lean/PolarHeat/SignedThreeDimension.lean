/-
Trace the three-axis root multiplicities to compute the dimension of the full tangent space.
-/
import PolarHeat.FrameDimension
import PolarHeat.SignedSupport
import PolarHeat.JacobiDimension

open Filter Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {f : ι → V}

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
namespace ClassicalType

variable [FiniteDimensional ℝ V] {ρ m s : ℝ} {e : Fin (2+1) → V} {Q : ι → Factor V}

theorem Family.three_dimension (a : Family ρ s 0 m e Q) (J : JacobiFrame Q) :
    (finrank ℝ J.E : ℝ) = 3*(1+s+2*m) := by
  have he := a.rows (fun _ => 1) (fun _ => rfl)
  norm_num [mass,Fin.sum_univ_succ,pair] at he
  rw [J.dimension,a.hf.rank a.spans,Fintype.card_fin,he]
  push_cast
  ring

end ClassicalType

end
end PolarHeat
