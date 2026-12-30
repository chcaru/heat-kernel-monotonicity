/-
Average a functional over one even flip, preserving its values on periodic functions.
-/
import PolarHeat.TensorOrthogonal
import PolarHeat.ZonalShift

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

def shiftBy (w : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun F x := F (x+w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def symmetrize (T : (V → ℝ) →ₗ[ℝ] ℝ) (w : V) := (1/2:ℝ) • (T + T.comp (shiftBy w))

omit [InnerProductSpace ℝ V] in
theorem symm_apply (T : (V → ℝ) →ₗ[ℝ] ℝ) (w : V) (F : V → ℝ) :
    symmetrize T w F = (1/2:ℝ)*(T F + T (fun x => F (x+w))) := rfl

omit [InnerProductSpace ℝ V] in
theorem symm_periodic {F : V → ℝ} {w : V} (T : (V → ℝ) →ₗ[ℝ] ℝ)
    (hw : w ∈ L) (hp : Periodic L F) : symmetrize T w F = T F := by
  have he : (fun x => F (x+w)) = F := by
    ext1 x
    simpa using (hp (x+w) _ hw).symm
  rw [symm_apply,he]; ring

theorem symm_zonal (h : Chart r f) (s : ℝ) (i j : Fin (n+1)) (J : Fin (n+1) → ℕ) :
    symmetrize T (f i+f j) (tensor r s f J) =
      (1/2:ℝ)*(1+(-1:ℝ)^(J i+J j)) * T (tensor r s f J) := by
  have he : (fun x => tensor r s f J (x+(f i+f j))) =
      ((-1:ℝ)^(J i+J j)) • tensor r s f J := by
    funext x
    rw [← add_assoc,tensor_shift h,tensor_shift h,pow_add,Pi.smul_apply,smul_eq_mul]
    ring
  rw [symm_apply,he,map_smul,smul_eq_mul]
  ring

end Spheres
end
end PolarHeat.ClassicalType
