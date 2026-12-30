/-
Degree-one products and trace-free quadratic projections in the metric-normalized angular coordinates.
-/
import PolarHeat.DegreeWeights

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

def coordinate (r : ℝ) (f : Fin (n+1) → V) (x : V) (i) := cos (π*entry r f x i)
def quadraticTerm (r s : ℝ) (f : Fin (n+1) → V) (x : V) :=
  (s+1)*(s+4)/2 * ∑ i, ((s+2)*coordinate r f x i ^ 2 -1)/(s+1)
def linearTerm (r s : ℝ) (f : Fin (n+1) → V) (x : V) :=
  (s+2)^(n+1) * ∏ i, coordinate r f x i

theorem pair_tensor (r s : ℝ) (f : Fin (n+1) → V) (x : V) (i) :
    tensor r s f (pairDegree i) x = ((s+2)*coordinate r f x i ^ 2 -1)/(s+1) := by
  rw [tensor,prod_eq_single i]
  · simp [pairDegree,quadratic,coordinate]
  · intro j _ he; simp [pairDegree,he]
  simp

theorem full_tensor (r s : ℝ) (f : Fin (n+1) → V) (x : V) :
    tensor r s f 1 x = ∏ i, coordinate r f x i := by simp [tensor,coordinate]

theorem linear_term (hs : 0 < s) (r : ℝ) (f : Fin (n+1) → V) :
    expansion r s f {1} = linearTerm r s f := by
  ext1 x
  rw [expansion,sum_singleton,Pi.smul_apply,smul_eq_mul,full_weight hs,full_tensor]
  rfl

end Spheres
end
end PolarHeat.ClassicalType
