/-
The degree-two pole projection is the sum of all one-coordinate quadratic projections.
-/
import PolarHeat.QuadraticSphere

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

def pairSet (n : ℕ) := Finset.univ.image (pairDegree (n := n))

theorem pair_injective (n : ℕ) : Function.Injective (pairDegree (n := n)) := by
  intro i j h
  by_contra he
  have ht := congrFun h i
  simp [pairDegree,he] at ht

theorem one_not_mem (n : ℕ) : 1 ∉ pairSet n := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  have ht := congrFun he i
  simp [pairDegree] at ht

theorem quadratic_term (hs : 0 < s) (r : ℝ) (f : Fin (n+1) → V) :
    expansion r s f (pairSet n) = quadraticTerm r s f := by
  ext1 x
  rw [expansion,pairSet,sum_image (pair_injective n).injOn,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,pair_weight hs,pair_tensor,quadraticTerm,← mul_sum]

theorem both_terms (hs : 0 < s) (r : ℝ) (f : Fin (n+1) → V) :
    expansion r s f (insert 1 (pairSet n)) = quadraticTerm r s f + linearTerm r s f := by
  rw [← quadratic_term hs,← linear_term hs]
  unfold expansion
  rw [sum_insert (one_not_mem n),sum_singleton,add_comm]

end Spheres
end
end PolarHeat.ClassicalType
