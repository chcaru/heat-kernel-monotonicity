/-
The real and imaginary parts of the realification of a complex matrix, written as linear maps.
-/
import PolarHeat.SevenOpposites

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

abbrev Double (ι : Type) := ι ⊕ ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def re (ι : Type) : Mat ι →ₗ[ℝ] Mat (Double ι) where
  toFun A := fromBlocks A 0 0 A
  map_add' A B := by
    ext (i|i) (j|j) <;> simp
  map_smul' c A := by
    ext (i|i) (j|j) <;> simp

def im (ι : Type) : Mat ι →ₗ[ℝ] Mat (Double ι) where
  toFun A := fromBlocks 0 (-A) A 0
  map_add' A B := by
    ext (i|i) (j|j) <;> simp [add_comm]
  map_smul' c A := by
    ext (i|i) (j|j) <;> simp

omit [Fintype ι] [DecidableEq ι] in
lemma re_t (A : Mat ι) : (re ι A)ᵀ = re ι Aᵀ := by
  simp [re,fromBlocks_transpose]

omit [Fintype ι] [DecidableEq ι] in
lemma im_t (A : Mat ι) : (im ι A)ᵀ = -im ι Aᵀ := by
  ext (i|i) (j|j) <;> simp [im]

end
end PolarHeat.Seven
