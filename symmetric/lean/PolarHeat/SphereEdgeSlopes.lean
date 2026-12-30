/-
Both individual pole derivatives at one third, with their signs and dimensions.
-/
import PolarHeat.SphereEdgeSquares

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

variable (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
include h hj hk he

omit h hj hk he in
lemma cos_slope :
    HasDerivAt (fun t : ℝ => cos (π*t)) (-(√3/2)*π) (1/3:ℝ) := by
  have a := ((hasDerivAt_id' (1/3:ℝ)).const_mul Real.pi).cos
  rw [show π*(1/3) = π/3 by ring,sin_pi_div_three,mul_one] at a
  exact a

theorem quadratic_slope (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => quadraticTerm r s f (f 0 + u • direction f j k))
      (-3*(s+4)*(s+2)*π*√3/4) (1/3:ℝ) := by
  simp_rw [edge_pair h hj hk he hs]
  have a := (((((cos_slope.pow 2).const_mul 3).const_add ((n:ℝ)+1-3)).const_mul (s+2)).sub_const
    ((n:ℝ)+1)).const_mul ((s+4)/2)
  convert a using 1 <;> try rfl
  rw [show π*(1/3) = π/3 by ring,cos_pi_div_three]
  norm_num
  ring

theorem linear_slope (s : ℝ) :
    HasDerivAt (fun u : ℝ => linearTerm r s f (f 0 + u • direction f j k))
      ((s+2)^(n+1)*3*π*√3/8) (1/3:ℝ) := by
  simp_rw [edge_odd h hj hk he]
  convert ((cos_slope.pow 3).neg.const_mul ((s+2)^(n+1))) using 1 <;> try rfl
  rw [show π*(1/3) = π/3 by ring,cos_pi_div_three]
  norm_num
  ring

end Spheres
end
end PolarHeat.ClassicalType
