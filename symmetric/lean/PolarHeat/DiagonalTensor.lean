/-
Product norm factors, with a separate Kronecker delta for every degree.
-/
import PolarHeat.TensorBalance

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

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

def gram (s : ℝ) (J B : Fin (n+1) → ℕ) := ∏ i, diagonal s (J i) (B i)
def sizeSq (s : ℝ) (J : Fin (n+1) → ℕ) := ∏ i, massSq s (J i)

theorem gram_eq (s : ℝ) (J B : Fin (n+1) → ℕ) :
    gram s J B = if J = B then sizeSq s J else 0 := by
  split
  · subst B
    simp [gram,diagonal,sizeSq]
  rename_i hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact prod_eq_zero (mem_univ i) (by simp [diagonal,hi])

theorem gram_update (s : ℝ) (J B : Fin (n+1) → ℕ) (i) :
    diagonal s (J i) (B i) *
      gram s (Function.update J i 0) (Function.update B i 0) = gram s J B := by
  unfold gram
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => diagonal s (J j) (B j)) (mem_univ i)]
  rw [Function.update_self,Function.update_self,show diagonal s 0 0 = 1 by simp [diagonal,massSq],one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp only [Function.update_of_ne (mem_erase.mp hj).1]

theorem size_pos (hs : 0 < s) (J : Fin (n+1) → ℕ) : 0 < sizeSq s J :=
  Finset.prod_pos fun i _ => mass_pos hs (J i)

end Spheres
end
end PolarHeat.ClassicalType
