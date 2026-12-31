/-
The complex structure and the antilinear constraint in real block coordinates.
-/
import PolarHeat.SevenReversal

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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def anti (A : Mat ι) : Mat (Double ι) := fromBlocks A 0 0 (-A)
def complexI (ι : Type) [DecidableEq ι] := im ι (1 : Mat ι)

lemma anti_real {A B : Mat ι} (h : A * B = B * A) :
    Commute (anti A) (re ι B) := by
  change _ * _ = _ * _
  simp [anti,re,fromBlocks_multiply,h]

lemma anti_imag {A B : Mat ι} (h : A * B = -(B * A)) :
    Commute (anti A) (im ι B) := by
  change _ * _ = _ * _
  simp [anti,im,fromBlocks_multiply,h]

lemma I_real (A : Mat ι) : Commute (complexI ι) (re ι A) := by
  change _ * _ = _ * _
  rw [complexI,im_re,re_im,Matrix.mul_one,Matrix.one_mul]

lemma I_imag (A : Mat ι) : Commute (complexI ι) (im ι A) := by
  change _ * _ = _ * _
  rw [complexI,im_im,im_im,Matrix.mul_one,Matrix.one_mul]

end
end PolarHeat.Seven
