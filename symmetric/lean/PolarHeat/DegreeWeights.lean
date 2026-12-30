/-
Squared norms and pole weights of the linear and trace-free quadratic factors.
-/
import PolarHeat.SphereCandidates
import PolarHeat.ZonalLayer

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

theorem mass_one (hs : 0 < s) : massSq s 1 = (s+2)⁻¹ := by
  rw [massSq,up_zero hs,massSq,down]
  simp
  ring

theorem mass_two (hs : 0 < s) : massSq s 2 = 2 / ((s+1)*(s+4)) := by
  rw [massSq,mass_one hs,up,down]
  push_cast
  field_simp
  ring

theorem pair_weight (hs : 0 < s) (i : Fin (n+1)) :
    (sizeSq s (pairDegree i))⁻¹ = (s+1)*(s+4)/2 := by
  rw [sizeSq,prod_eq_single i]
  · simp [pairDegree,mass_two hs]
  · intro j _ he
    rw [pairDegree,if_neg he,massSq]
  simp

theorem full_weight (hs : 0 < s) (n : ℕ) :
    (sizeSq (n := n) s 1)⁻¹ = (s+2)^(n+1) := by simp [sizeSq,mass_one hs]

end Spheres
end
end PolarHeat.ClassicalType
