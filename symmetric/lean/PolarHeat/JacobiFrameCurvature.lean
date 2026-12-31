/-
Identify the radial second derivative with the full signed triple bracket by the joint eigenspace resolution.
-/
import PolarHeat.JacobiFormJet
import PolarHeat.RootFrame

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H)

variable [FiniteDimensional ℝ T] {F : Submodule ℝ T} (h : M.Flat F)
    [Fintype (M.Root F)]

theorem frame_jet (v : F) (z : T) : Jet (fun t => (M.frame h).form (t • v) z)
    (-(2/3)*⟪M.rho v z v,z⟫) := by
  have ha : M.jac v v (F.starProjection z) = 0 := by
    have hm : F.starProjection z ∈ M.joint (F:=F) 0 := by
      rw [M.joint_zero h]; exact F.starProjection_apply_mem z
    simpa using M.mem_joint.mp hm v v
  have he : ⟪M.rho v z v,z⟫ =
      ∑ i : M.Root F, (π * ⟪(M.roots h i).a,v⟫)^2 *
        ‖(M.joint i.1).starProjection z‖^2 := by
    change ⟪M.jac v v z,z⟫ = _
    rw [real_inner_comm]
    have hz := congrArg (M.jac v v) (M.projections h z)
    rw [map_add,ha,zero_add,map_sum] at hz
    rw [hz,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [M.root_eq h i ((M.joint i.1).starProjection_apply_mem z),real_inner_smul_right,
      SymmetricPair.inner_project,M.pairing h i,pow_two ⟪M.weight h i,v⟫]
  rw [he]
  exact form_jet (M.frame h) v z

end NormalCurvature
end
end PolarHeat
