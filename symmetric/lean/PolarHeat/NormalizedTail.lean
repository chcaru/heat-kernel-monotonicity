/-
The second-order remainder after division by the leading polar amplitude has a full spatial limit.
-/
import PolarHeat.RelativeC2

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

def normalizedTail (t : ℝ) (y : V) := a.remainder t y * (a.F 0 y)⁻¹

theorem normalized_limit :
    Spatial.Limit x a.normalizedTail (fun y => a.poly.rest 0 y * (a.F 0 y)⁻¹) := by
  have hh : Spatial.Limit x a.remainder (a.poly.rest 0) :=
    ⟨atStart_pos.mono (fun _ ht => (a.continuous_remainder ht).contDiffAt),
      (amplitude_slice a.poly.tail.contDiffAt).of_le (by decide),a.tail_value,
      a.tail_gradient,a.tail_hessian⟩
  have hi : a.F 0 x ≠ 0 := a.base.self_of_nhds.trans_ne (exp_pos _).ne'
  exact hh.mul (Spatial.constant ((a.smooth_zero.contDiffAt.inv hi).of_le (by decide)))

end InteriorAt
end
end PolarHeat.Riemann
