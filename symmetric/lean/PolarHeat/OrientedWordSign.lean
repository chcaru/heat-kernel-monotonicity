/-
The relative sign of an orthogonal word is independent of the exponential representative of the point.
-/
import PolarHeat.CompactExponentialChoice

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

variable {M} [FiniteDimensional ℝ T] {X : Type} [MetricSpace X] [CompactSpace X]
    (q : M.Orbit X)

namespace MatchedPeriods
variable (d : M.MatchedPeriods F o)
include d

lemma sign_independent {C : Op G} (hu : U ∈ M.G) (h : M.system.Paired D U C)
    (hv : M.point v = U M.o) (hw : M.point w = U M.o) :
    o.sign (star (D.shift v) * C) = o.sign (star (D.shift w) * C) := by
  have e := d.descend (hv.trans hw.symm)
  have g := M.same_mirror d.triples d.rigid (M.travel_mem w) hu (d.triples.moves w) h hw
  rw [o.law e.left e.right h.right e.mirror g,e.positive,one_mul]

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
