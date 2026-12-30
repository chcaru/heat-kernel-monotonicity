/-
Fixed vectors and endpoint tangents give two null directions for the Jacobi calculation.
-/
import PolarHeat.MovingDirections
import PolarHeat.JacobiNorm

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

theorem fixed_kernel (hv : v ∈ s.fixedSpace) (hw : w ∈ s.space) :
    M.jac v v w = 0 := by
  have hd := M.d_action (M.bracket_mem v w) v
  have he : (fun t => M.action (flow ⁅M.P v,M.P w⁆ t) v) = (fun _ => v) :=
    funext fun t => hv.2 _ (s.bracket v hv.1 w hw t)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 v)

include s in
theorem null (hv : v ∈ F) (he : M.point v = y) (hw : w ∈ s.space) :
    fderiv ℝ M.point v (M.jac v v w) = 0 := by
  rw [M.jac_apply,rho,M.d_stabilizer (M.bracket_mem _ _),he]
  have hd : HasDerivAt (fun t => flow ⁅M.P v,M.P w⁆ t y) (⁅M.P v,M.P w⁆ y) 0 := by
    simpa using (init ⁅M.P v,M.P w⁆).clm_apply (hasDerivAt_const (0:ℝ) y)
  rw [show (fun t => flow ⁅M.P v,M.P w⁆ t y) = (fun _ => y) from
    funext fun t => s.fixes _ (s.bracket v (s.axis hv) w hw t)] at hd
  exact hd.unique (hasDerivAt_const 0 y)

variable [FiniteDimensional ℝ T] (h : M.Flat F) [Fintype (M.Root F)]

theorem killed (x : F) (he : M.point x = y) (hw : w ∈ s.space) :
    M.jacobi h x (M.jac x x w) = 0 := by
  have hd := s.null x.2 he hw
  rw [M.d_point h] at hd
  apply M.faithful
  have ht := congrArg (fun z : H => star (M.travel x) z) hd
  rw [← mul_apply_eq_comp,(M.unitary (M.travel_mem x)).2,map_zero] at ht
  simpa using ht
end Slice
end SymmetricPair
end
end PolarHeat
