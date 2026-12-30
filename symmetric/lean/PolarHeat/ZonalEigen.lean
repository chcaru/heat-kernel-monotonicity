/-
The full tensor eigenvalue and normalized pole value for all compatible degrees.
-/
import PolarHeat.ZonalSlopes
import PolarHeat.ZonalAxes
import PolarHeat.MinimalPolynomial

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable [FiniteDimensional ℝ V]

theorem tensor_equation (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R)
    (J : Fin (n+1) → ℕ) (hx : Free R x) :
    radialOp R (tensor r s f J) x = -level r s J * tensor r s f J x := by
  rw [radial h,level,total,show -(π^2 / r * (∑ i, eigen s (J i))) * tensor r s f J x =
    r⁻¹ * ∑ i, -(π^2 * eigen s (J i)) * tensor r s f J x by
      rw [← sum_mul,sum_neg_distrib,← mul_sum]; ring]
  refine congrArg (r⁻¹ * ·) (sum_congr rfl fun i _ => ?_)
  rw [slope h.toChart,second_slope h.toChart,factor _ _ _ _ _ i]
  linear_combination π^2 * rest r s f J i x * equation hs (J i) (regular h hs p hx i)

theorem tensor_test (h : Weights r 0 s f R) (hs : 0 < s) (p : Simple R)
    (ha : Aligned J) {e : ℝ} (he : rate e = level r s J) :
    Test (even f) R e (tensor r s f J) :=
  ⟨(aligned_periodic h.toChart hs).mpr ha,tensor_smooth _ _ _ _,
    fun _ hx => he.symm ▸ tensor_equation h hs p J hx⟩

end Spheres
end
end PolarHeat.ClassicalType
