/-
Maximal flat period classification on the symmetric orbit, including coupled sphere sectors.
-/
import PolarHeat.SectorFlatLists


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

include d c q

theorem sector_flat (i : Piece (M.roots h) (M.periods h)) :
    ∃ A : Prop, Dichotomy (q.piece (M.side i.val)) A ∧
      (A → FlatList (within (M.periods h) i.val)) := by
  have u := q.sector_realizes h d i
  rcases d.factors i.val i.2 with he | hj | ⟨j,k,hjk,_,hp⟩
  · exact u.periods_in c (.inl he)
  · exact u.periods_in c (.inr hj)
  refine ⟨_,q.sector_allowed h d c cartan_problem.blocks i,fun _ => ?_⟩
  rw [hp]
  exact hjk.flat_list c.periods

theorem flat_periods {K : ℝ → X → X → ℝ} (k : Canonical K) (hi : InfinitelyOften K) :
    FlatList (M.periods h) := by
  haveI : Nonempty X := ⟨q.o⟩
  let J := Piece (M.roots h) (M.periods h)
  let P := M.metric_product h d q
  let Y : J → Type := fun i => q.piece (M.side i.val)
  haveI : ∀ i, CompactSpace (Y i) := P.factor_compact
  choose A ha hl using q.sector_flat h d c
  have hd := k.classify (Dichotomy.product P (D := A) ha)
  have hp := (hd.equivalent.out 1 2).mp (infinitely_iff.mp hi)
  exact d.flat_list (fun i => hl i (hp i))

end Orbit
end SymmetricPair
end
end PolarHeat
