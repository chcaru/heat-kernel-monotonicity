/-
The pole symmetry is the inverse, including at the cut locus. The constructed law makes both translations isometries.
-/
import PolarHeat.OrbitLaw
import PolarHeat.LeafReflection

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open NormedSpace
namespace SideCorrection
variable {M} {D : T →L[ℝ] H →L[ℝ] H} (d : M.SideCorrection D)
include d

variable {X : Type} [MetricSpace X] (q : M.Orbit X)

lemma prod_inverse (x : X) : d.product q (q.move M.S x) x = q.o := by
  obtain ⟨v,rfl,-⟩ := q.shortest x
  rw [q.reverse_exp,d.product_left,← d.left_center q v,left,left,
    ← q.mul (d.left_mem (-v)) (d.left_mem v)]
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  rw [map_neg,map_neg,← neg_add,
    ← exp_add_of_commute (Commute.refl (M.P v + D v)).neg_left,neg_add_cancel,NormedSpace.exp_zero,
    q.move_one]

abbrev group (d : M.SideCorrection D) (q : M.Orbit X) : Group X where
  mul := d.product q
  one := q.o
  inv := q.move M.S
  mul_assoc := d.prod_assoc q
  one_mul := d.prod_left_one q
  mul_one := d.prod_right_one q
  inv_mul_cancel := d.prod_inverse q

lemma iso_left (x : X) : Isometry (d.product q x) := (d.left q (logAtPole q x)).isometry

lemma iso_right (x : X) : Isometry (fun y => d.product q y x) := by
  obtain ⟨v,rfl,-⟩ := q.shortest x
  simp only [d.product_right]
  exact (d.right q v).isometry

end SideCorrection

end SymmetricPair
end
end PolarHeat
