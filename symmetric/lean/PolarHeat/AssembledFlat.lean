/-
Exponential flat coordinates of the metric product map, simultaneously on all summands.
-/
import PolarHeat.MarkedProduct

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
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Deck

variable (d : Decomposition (M.roots h) (M.periods h))
include d

variable [Fintype (M.Root F)] {X : Type} [MetricSpace X] (q : M.Orbit X)
open Riemann

def leafChart (S : Submodule ℝ F) (v : S) : q.piece (M.side S) :=
  q.coord ((M.side_axis h).mpr v.property)

theorem factorChart (x : F) (i : Piece (M.roots h) (M.periods h)) :
    (M.metric_product h d q).e (q.exp x) i =
      M.leafChart h q i.val (i.val.orthogonalProjectionOnto x) := by
  let b := M.orbit_factors h d q
  let v := fun j : Piece (M.roots h) (M.periods h) => (j.val.starProjection x : T)
  have hv (j) : v j ∈ M.side j.val :=
    (M.side_axis h).mpr (j.val.starProjection_apply_mem _)
  have hs : ∑ j, v j = x := by
    have hm := congrArg F.subtype (d.resolves x)
    rw [map_sum] at hm
    exact hm
  have he := b.apply hv
  rw [hs] at he
  exact congrFun ((M.metric_product h d q).e.apply_eq_iff_eq_symm_apply.mpr
    (show q.exp x = (M.metric_product h d q).e.symm (fun j => q.coord (hv j)) from he.symm)) i
end SymmetricPair
end
end PolarHeat
