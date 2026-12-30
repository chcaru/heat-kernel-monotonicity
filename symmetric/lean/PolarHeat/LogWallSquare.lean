/-
The polar Jacobian with its constant power of π and both free and singular density factors.
-/
import PolarHeat.IncidentSingleRatio
import PolarHeat.WholeConeWeight
import PolarHeat.PolarDensity

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

theorem wall_square (h : StarFlow R G) (q x : V) :
    exp (logWall R q x)^2 = ∏ i, exp (logPart q x (R i).a) ^ mult (R i) := by
  rw [sq,← exp_add,logWall,← sum_add_distrib,exp_sum]
  exact prod_congr rfl fun i _ => by rw [← add_mul,add_halves,← mult_eq h,exp_nat_mul]

theorem whole_ratio (h : StarFlow R G) (q x : V) (he : ∀ i, ¬inc (q+x) (R i).a) :
    jac R (fun i => mult (R i)) (q+x) =
      π^(height R univ) * exp (logWall R q x)^2 * whole R q x := by
  rw [jac,wall_square h,height,← prod_pow_eq_pow_sum,whole,incident,prod_filter,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Factor.phase,← single_ratio (he i),mul_pow,mul_pow]
  split <;> simp

end
end PolarHeat.Stratum
