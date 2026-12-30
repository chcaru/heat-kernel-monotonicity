/-
Smooth tensor products of the normalized angular functions and separation along an axis.
-/
import PolarHeat.ZonalEquation
import PolarHeat.ProductRadial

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

def tensor (r s : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ) (x : V) :=
  ∏ i, zonal s (J i) (π * entry r f x i)

def rest (r s : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ) (i : Fin (n+1)) (x : V) :=
  ∏ j ∈ univ.erase i, zonal s (J j) (π * entry r f x j)

theorem tensor_zero (hs : 0 < s) : tensor r s f J 0 = 1 := by
  simp [tensor,entry,pole hs]

theorem tensor_smooth (r s : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ) :
    ContDiff ℝ ∞ (tensor r s f J) := by
  refine contDiff_prod fun i _ => (smooth s (J i)).comp ?_
  unfold entry
  exact contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)

theorem factor (r s : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ) (x : V) (i) :
    tensor r s f J x = zonal s (J i) (π * entry r f x i) * rest r s f J i x :=
  (mul_prod_erase univ _ (mem_univ i)).symm

theorem shift (h : Chart r f) (x : V) (i) (u : ℝ) :
    π * entry r f (x+u • f i) i = π * entry r f x i + u * π := by
  rw [entry,inner_add_right,real_inner_smul_right,h.dual,if_pos rfl,entry]
  ring

theorem rest_shift (h : Chart r f) (s : ℝ) (J : Fin (n+1) → ℕ) (x : V) (i) (u : ℝ) :
    rest r s f J i (x+u • f i) = rest r s f J i x := by
  refine prod_congr rfl fun j hj => ?_
  simp [entry,inner_add_right,real_inner_smul_right,h.dual,(mem_erase.mp hj).1]

end Spheres
end
end PolarHeat.ClassicalType
