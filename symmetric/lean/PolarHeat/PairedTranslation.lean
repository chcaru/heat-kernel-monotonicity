/-
Exponentiating a product of two translations on the homogeneous orbit agrees with the oriented matrix product.
-/
import PolarHeat.OrientedMotion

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

include q in
theorem translate (x y : T) (he : M.point v = M.travel x (M.point y)) :
    o.Same (D.shift v) (D.shift x * D.shift y) := by
  let A : ℝ → Op H := fun t => M.travel (t • x) * M.travel (t • y)
  let C : ℝ → Op G := fun t => D.shift (t • x) * D.shift (t • y)
  have hc (D : CartanMatrix.System T G) (z : T) :
      Continuous (fun t : ℝ => D.shift (t • z)) :=
    D.shift_continuous.comp (continuous_id.smul continuous_const)
  have hm (z : T) : Continuous (fun t : ℝ => M.travel (t • z)) :=
    M.system.shift_continuous.comp (continuous_id.smul continuous_const)
  have ht := d.motion q A C ((hm x).mul (hm y)) ((hc D x).mul (hc D y))
    (fun _ => M.mul (M.travel_mem _) (M.travel_mem _))
    (fun t => (d.triples.moves (t • x)).mul (d.triples.moves (t • y)))
    (by simp [A,M.travel_zero]) (by simp [C,D.shift_zero]) 1 (v := v)
    (by rw [he];simp only [A,one_smul];rfl)
  simpa only [C,one_smul] using ht

end MatchedPeriods

end SymmetricPair
end
end PolarHeat
