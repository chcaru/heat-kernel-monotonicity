/-
The intrinsic matrix coordinates on the tangent space send the selected basis to the standard matrix units.
-/
import PolarHeat.GrassmannMatrixSystem
import PolarHeat.RealMatrixTriple
import Mathlib.LinearAlgebra.Matrix.StdBasis

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow CartanMatrix ThreePlane

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

variable (ht : finrank ℝ T = (3+s)*3)

def coordinates (d : M.ShortBasis X r s f) (ht : finrank ℝ T = (3+s)*3) :
    T ≃ₗ[ℝ] Tangent s := (d.basis ht).equiv (Matrix.stdBasis ℝ _ _) (Equiv.refl _)

lemma coordinates_apply (p : Row s) (i : Fin 3) :
    d.coordinates ht (d.entry p i) = Matrix.single p i 1 := by
  have h := (d.basis ht).equiv_apply (p,i) (Matrix.stdBasis ℝ (Row s) (Fin 3)) (Equiv.refl _)
  rw [Equiv.refl_apply,Matrix.stdBasis_eq_single,d.basis_apply] at h
  exact h

lemma horizontal_image (p : Row s) (i : Fin 3) :
    (ThreePlane.system (d.coordinates ht)).P (d.entry p i) =
      oper (Index s) (horizontal p i) := by
  rw [system_apply,d.coordinates_apply,block_single]

end ShortBasis

end SymmetricPair
end
end PolarHeat
