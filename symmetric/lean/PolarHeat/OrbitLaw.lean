/-
Associativity follows by moving one factor to the opposite side. The law is independent of all geodesic choices.
-/
import PolarHeat.OrbitSides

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

omit d in
def logAtPole (q : M.Orbit X) (x : X) := (q.shortest x).choose

omit d in
lemma exp_logAtPole (x : X) : q.exp (logAtPole q x) = x := (q.shortest x).choose_spec.1

def product (d : M.SideCorrection D) (q : M.Orbit X) (x y : X) := d.left q (logAtPole q x) y

lemma product_right (x : X) (v : T) : d.product q x (q.exp v) = d.right q v x := by
  rw [product,d.balance,exp_logAtPole]

lemma product_left (v : T) (x : X) : d.product q (q.exp v) x = d.left q v x := by
  obtain ⟨w,rfl,-⟩ := q.shortest x
  rw [d.product_right,d.balance]

lemma prod_assoc (x y z : X) :
    d.product q (d.product q x y) z = d.product q x (d.product q y z) := by
  obtain ⟨v,rfl,-⟩ := q.shortest x
  obtain ⟨w,rfl,-⟩ := q.shortest z
  rw [d.product_right,d.product_left,d.product_left,d.product_right,d.interchange]

lemma prod_left_one (x : X) : d.product q q.o x = x := by
  obtain ⟨v,rfl,-⟩ := q.shortest x
  rw [d.product_right,d.right_center]

lemma prod_right_one (x : X) : d.product q x q.o = x := by
  obtain ⟨v,rfl,-⟩ := q.shortest x
  rw [d.product_left,d.left_center]

end SideCorrection

end SymmetricPair
end
end PolarHeat
