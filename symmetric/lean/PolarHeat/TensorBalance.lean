/-
The moment matrix commutes with the cosine recurrence in each degree separately.
-/
import PolarHeat.MatrixMoments
import PolarHeat.ZonalTensor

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

theorem update_tensor (r s : ℝ) (f : Fin (n+1) → V) (J : Fin (n+1) → ℕ)
    (i) (k : ℕ) (x : V) :
    tensor r s f (Function.update J i k) x =
      zonal s k (π*entry r f x i) * rest r s f J i x := by
  rw [factor _ _ _ _ x i,Function.update_self]
  congr 1
  refine prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem tensor_commutes (hs : 0 < s) (T : (V → ℝ) →ₗ[ℝ] ℝ)
    (r : ℝ) (f : Fin (n+1) → V) (J B : Fin (n+1) → ℕ) (i) :
    Commutes s (fun a b => T (tensor r s f (Function.update J i a) *
      tensor r s f (Function.update B i b))) := by
  convert matrix hs T (fun x => π*entry r f x i) (rest r s f J i * rest r s f B i) using 1
  funext a b
  congr 1
  ext1 x
  simp only [Pi.mul_apply,update_tensor]
  ring

end Spheres
end
end PolarHeat.ClassicalType
