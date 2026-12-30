/-
Lift the period decomposition to a full metric product of the original orbit, with one factor per sector.
-/
import PolarHeat.OrbitProduct
import PolarHeat.SectorProjections
import PolarHeat.SummandDistance
import PolarHeat.RootFrame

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

theorem partition (s : Piece (M.roots h) (M.periods h)) : M.Partition h s.val := by
  intro j
  rw [← M.normalization]
  exact (d.separates s j).imp (fun h => Submodule.smul_mem _ _ h)
    (fun h => Submodule.smul_mem _ _ h)

theorem resolve_sides : (⨆ s : Piece (M.roots h) (M.periods h), M.side s.val) = ⊤ := by
  let B := ⨆ s : Piece (M.roots h) (M.periods h), M.side s.val
  apply top_unique
  intro v hv'
  clear hv'
  change v ∈ B
  induction v using M.split_induction h with
  | flat v hv =>
    have hg : ⊤ ≤ B.comap F.subtype := by
      rw [← d.span]
      exact iSup_le fun i x hx => le_iSup (fun i : Piece (M.roots h) (M.periods h) =>
        M.side i.val) i ((M.side_axis h).mpr hx)
    exact hg (show (⟨v,hv⟩ : F) ∈ (⊤ : Submodule ℝ F) from trivial)
  | root j v hv =>
    let s : Piece (M.roots h) (M.periods h) := ⟨_,sector_in _ _ j⟩
    have hs : M.weight h j ∈ s.val := by
      rw [← M.normalization]
      exact s.val.smul_mem _ (together.refl ..).mem
    exact le_iSup (fun i : Piece (M.roots h) (M.periods h) => M.side i.val) s
      (M.side_root h hs hv)
  | add _ _ hx hy => exact B.add_mem hx hy

variable {X : Type} [MetricSpace X] (q : M.Orbit X)

theorem orbit_factors : q.Factors
    (fun i : Piece (M.roots h) (M.periods h) => M.side i.val) where
  full := M.resolve_sides h d
  perp i _ hij := M.side_disjoint h (M.partition h d i) (d.complementary hij)
  sum i := M.side_summand h (M.partition h d i)
  radial i _ hv _ hw := q.radial_split h (M.partition h d i) (d.projected i) hv hw

def metric_product [Fintype (M.Root F)] (d : Decomposition (M.roots h) (M.periods h)) (q : M.Orbit X) :
    MetricProduct X (fun i : Piece (M.roots h) (M.periods h) => q.piece (M.side i.val)) :=
  (M.orbit_factors h d q).metric

end SymmetricPair
end
end PolarHeat
