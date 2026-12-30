/-
The weighted moment is scalar on every block and zero on the Euclidean summand.
-/
import PolarHeat.RootScalar
import PolarHeat.SectorGeometry

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Curved

variable (p : Periods R L Q) (w : Weyl R)
include p w

theorem scalar (hx : x ∈ block R i) : curvature R x = kappa R i • x := by
  apply ext_inner_right ℝ
  intro y
  rw [symmetric,real_inner_smul_left]
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,hj,rfl⟩ := ha
    rw [symmetric,(eigen p w j).2,equal p w hj,real_inner_smul_left]
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right,inner_add_left,hu,hv,mul_add]
  | smul r u _ hu => rw [real_inner_smul_right,real_inner_smul_left,hu,mul_left_comm]

omit p w in
lemma zero (hx : x ∈ (curved R)ᗮ) : curvature R x = 0 := by
  have he (i : ι) : ⟪(R i).a,x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  simp [curvature,he]

end Curved
end
end PolarHeat.Deck
