/-
Replace selected factors by multiple-angle cosines in one product.
-/
import PolarHeat.CosineDegrees
import PolarHeat.CosineSpan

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

variable {A : Packet V} {S : Finset (Fin (n+1))}

def mixed (r s : ℝ) (f : Fin (n+1) → V) (S : Finset (Fin (n+1)))
    (J : Fin (n+1) → ℕ) (x : V) :=
  ∏ i, if i ∈ S then cos ((J i:ℝ)*(π*entry r f x i)) else zonal s (J i) (π*entry r f x i)

def otherFactors (r s : ℝ) (f : Fin (n+1) → V) (S : Finset (Fin (n+1)))
    (J : Fin (n+1) → ℕ) (i : Fin (n+1)) (x : V) :=
  ∏ j ∈ univ.erase i, if j ∈ S then cos ((J j:ℝ)*(π*entry r f x j))
    else zonal s (J j) (π*entry r f x j)

theorem insert_cos (r s : ℝ) (f : Fin (n+1) → V) (S : Finset (Fin (n+1)))
    (J : Fin (n+1) → ℕ) (i) :
    mixed r s f (insert i S) J = fun x =>
      cos ((J i:ℝ)*(π*entry r f x i)) * otherFactors r s f S J i x := by
  funext x
  rw [mixed,← mul_prod_erase univ _ (mem_univ i),if_pos (mem_insert_self i S)]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp [(mem_erase.mp hj).1]

theorem insert_zonal (r s : ℝ) (f : Fin (n+1) → V)
    (J : Fin (n+1) → ℕ) (hi : i ∉ S) (k : ℕ) :
    mixed r s f S (Function.update J i k) = fun x =>
      zonal s k (π*entry r f x i) * otherFactors r s f S J i x := by
  funext x
  rw [mixed,← mul_prod_erase univ _ (mem_univ i),if_neg hi,Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp only [Function.update_of_ne (mem_erase.mp hj).1]

end Spheres
end
end PolarHeat.ClassicalType
