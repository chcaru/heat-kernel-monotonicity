/-
Comparison data consisting of the tangent triple identity and a period calculation on just one flat.
-/
import PolarHeat.CartanCentralRotation
import PolarHeat.CartanFlatShift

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

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {D : CartanMatrix.System T G} {o : D.Orientation}

structure MatchedPeriods (F : Submodule ℝ T) (o : D.Orientation) : Prop where
  flat : M.Flat F
  triples : M.system.SameTriples D
  rigid : D.Rigid
  period : ∀ a : F, M.point a = M.o ↔ o.Same 1 (D.shift a)

namespace MatchedPeriods
variable {M} (d : M.MatchedPeriods F o)
include d

theorem in_flat (x y : F) (h : M.point x = M.point y) :
    o.Same (D.shift x) (D.shift y) := by
  have hc := d.flat.abelian y y.property x x.property
  have he := (d.period (y-x)).mp ((M.point_sub hc).mpr h.symm)
  have hd := d.triples.commutes (u := (y:T)) (v := (x:T)) hc
  have hn : Commute (D.P (-(x:T))) (D.P y) := by rw [map_neg];exact hd.symm.neg_left
  rw [Submodule.coe_sub,← neg_add_eq_sub,D.shift_add hn,D.shift_neg] at he
  exact CartanMatrix.System.Orientation.from_relative (D.shift_mem _) he

lemma reflection (h : M.point v = M.point w) :
    D.mirror (D.shift v) = D.mirror (D.shift w) :=
  M.same_mirror d.triples d.rigid (M.travel_mem _) (M.travel_mem _)
    (d.triples.moves v) (d.triples.moves w) h

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
