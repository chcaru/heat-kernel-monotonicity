/-
The infinitesimal action on a coordinate two-plane.
-/
import PolarHeat.BladePairing

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma unit_mul (a b c d : ι) :
    (single a b 1 : Mat ι) * single c d 1 = if b = c then single a d 1 else 0 := by
  split
  · subst c
    simp [single_mul_single_same]
  · exact single_mul_single_of_ne _ _ _ _ ‹_› _

lemma blade_mul (a b c d : ι) : (blade a b).val * single c d 1 =
    (if b = c then single a d 1 else (0 : Mat ι)) -
    if a = c then single b d 1 else 0 := by
  simp only [blade,Matrix.sub_mul,unit_mul]

lemma turn (a b c d : ι) : ⁅(blade a b).val,(blade c d).val⁆ =
    ((if b = c then (blade a d).val else 0) - (if a = c then (blade b d).val else 0)) -
    ((if b = d then (blade a c).val else 0) - (if a = d then (blade b c).val else 0)) := by
  have z (p : Prop) [Decidable p] (X Y : Mat ι) :
      (if p then X - Y else 0) = (if p then X else 0) - (if p then Y else 0) := by
    split <;> simp
  simp only [Ring.lie_def,blade,Matrix.mul_sub,Matrix.sub_mul,unit_mul,
    show (c = a) = (a = c) from propext eq_comm,show (c = b) = (b = c) from propext eq_comm,
    show (d = a) = (a = d) from propext eq_comm,show (d = b) = (b = d) from propext eq_comm,
    z]
  abel

end
end PolarHeat.RotationGroup
