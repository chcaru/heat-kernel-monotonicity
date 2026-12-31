/-
A bounded time integral on a compact parameter space.
-/
import PolarHeat.DualDuhamel

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {I : Type} [TopologicalSpace I] [CompactSpace I]

def timeInt (c : C(ℝ,I)) (a b : ℝ) : StrongDual ℝ C(I,ℝ) := by
  let L : C(I,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ s in a..b, f (c s)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp c.continuous).intervalIntegrable _ _)
        ((g.continuous.comp c.continuous).intervalIntegrable _ _)
      map_smul' := fun u f => intervalIntegral.integral_smul u (fun s => f (c s)) }
  refine L.mkContinuous |b-a| fun f => ?_
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => f.norm_coe_le_norm (c s)

theorem timeInt_apply (c : C(ℝ,I)) (a b : ℝ) (f : C(I,ℝ)) :
    timeInt c a b f = ∫ s in a..b, f (c s) := rfl

end
end PolarHeat.Riemann.Diffusion
