/-
Block multiplication and commutator formulas.
-/
import PolarHeat.SevenBlocks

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

lemma re_re (A B : Mat ι) : re ι A * re ι B = re ι (A*B) := by
  simp [re,fromBlocks_multiply]

lemma re_im (A B : Mat ι) : re ι A * im ι B = im ι (A*B) := by
  simp [re,im,fromBlocks_multiply]

lemma im_re (A B : Mat ι) : im ι A * re ι B = im ι (A*B) := by
  simp [re,im,fromBlocks_multiply]

lemma im_im (A B : Mat ι) : im ι A * im ι B = -re ι (A*B) := by
  rw [← map_neg]
  simp [im,re,fromBlocks_multiply]

lemma comm_rr (A B : Mat ι) : ⁅re ι A,re ι B⁆ = re ι ⁅A,B⁆ := by
  rw [Ring.lie_def,re_re,re_re,← map_sub,Ring.lie_def]

lemma comm_ri (A B : Mat ι) : ⁅re ι A,im ι B⁆ = im ι ⁅A,B⁆ := by
  rw [Ring.lie_def,re_im,im_re,← map_sub,Ring.lie_def]

lemma comm_ir (A B : Mat ι) : ⁅im ι A,re ι B⁆ = im ι ⁅A,B⁆ := by
  rw [Ring.lie_def,im_re,re_im,← map_sub,Ring.lie_def]

lemma comm_ii (A B : Mat ι) : ⁅im ι A,im ι B⁆ = -re ι ⁅A,B⁆ := by
  rw [Ring.lie_def,im_im,im_im,neg_sub_neg,← map_sub,Ring.lie_def,← map_neg,neg_sub]

end
end PolarHeat.Seven
