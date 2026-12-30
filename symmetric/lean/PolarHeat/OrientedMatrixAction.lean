/-
The oriented relation is an equivalence invariant under the orthogonal group.
-/
import PolarHeat.OrientedMatrixRelation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

namespace Orientation
variable {L} (o : L.Orientation) {J K : Op H}

variable {o}

lemma Same.symm (h : o.Same A B) : o.Same B A := by
  have he := o.law h.left h.right h.left h.mirror h.mirror.symm
  rw [h.left.1,o.one,h.positive,one_mul] at he
  exact ⟨h.right,h.left,h.mirror.symm,he.symm⟩

lemma Same.trans (h : o.Same A B) (g : o.Same B J) : o.Same A J :=
  ⟨h.left,g.right,h.mirror.trans g.mirror,by
    rw [o.law h.left h.right g.right h.mirror g.mirror,h.positive,g.positive,one_mul]⟩

lemma Same.move (h : o.Same A B) (hj : J ∈ unitary (Op H)) : o.Same (J*A) (J*B) := by
  refine ⟨mul_mem hj h.left,mul_mem hj h.right,?_,?_⟩
  · rw [L.mirror_mul,L.mirror_mul,h.mirror]
  rw [star_mul,← mul_assoc,mul_assoc (star A),hj.1,mul_one,h.positive]

lemma Same.relative (h : o.Same A B) : o.Same 1 (star A * B) := by
  simpa only [h.left.1] using h.move (star_unitary h.left)

lemma from_relative (ha : A ∈ unitary (Op H)) (h : o.Same 1 (star A * B)) : o.Same A B := by
  simpa only [← mul_assoc,ha.2,one_mul,mul_one] using h.move ha

end Orientation

end System

end CartanMatrix
end
end PolarHeat
