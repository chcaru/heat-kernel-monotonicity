/-
Infinitely many distinct good times force every separated metric factor onto the list, given the single-block geometry.
-/
import PolarHeat.SectorLabel

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Riemann Deck Submodule
variable [Fintype (M.Root F)] [CompactSpace X]
    (d : Decomposition (M.roots h) (M.periods h))
    (c : CentralForm (M.roots h) (M.periods h))

include q c d in
theorem sectors_listed (a : BlockGeometry) {K : ℝ → X → X → ℝ} (k : Canonical K)
    (hi : InfinitelyOften K) : Listed X := by
  haveI : Nonempty X := ⟨q.o⟩
  let I := Piece (M.roots h) (M.periods h)
  let P := M.metric_product h d q
  let Y : I → Type := fun i => q.piece (M.side i.val)
  haveI : ∀ i, CompactSpace (Y i) := P.factor_compact
  have hd := k.classify (Dichotomy.product P (D := fun i => Allowed (Y i))
    (q.sector_allowed h d c a))
  exact ⟨I,inferInstance,Y,inferInstance,P,(hd.equivalent.out 1 2).mp (infinitely_iff.mp hi)⟩

end Orbit
end SymmetricPair
end
end PolarHeat
