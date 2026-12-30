/-
A separated Euclidean sector vanishes if the orbit has a compact simply connected open source.
-/
import PolarHeat.NoTorusImage
import PolarHeat.FlatSector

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
include q

omit [Fintype (M.Root F)] [CompactSpace X] in
theorem leaf_source (p : M.Partition h S) (d : IndependentPeriods (M.periods h) S)
    (c : CompactSource X) : CompactSource (q.piece (M.side S)) := by
  let a := M.side_summand h p
  have b : Radial q (M.side S) := fun _ hv _ hw => q.radial_split h p d hv hw
  let P : Rectangle X (q.piece (M.side S)) (q.piece (M.side S)ᗮ) :=
    ⟨q.binary a b,q.binary_dist a b⟩
  exact P.compact_fst c

theorem full_of_source (d : IndependentPeriods (M.periods h) (curved (M.roots h)))
    (c : CompactSource X) : curved (M.roots h) = ⊤ := by
  let S := (curved (M.roots h))ᗮ
  have p : M.Partition h S := M.swap h (fun i => Or.inl (by
    rw [← M.normalization]
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))))
  haveI : IsEmpty (Members (M.roots h) S) := ⟨fun i =>
    M.roots_ne h i.1 (inner_self_eq_zero.mp
      (i.2 _ (subset_span (Set.mem_range_self i.1))))⟩
  obtain ⟨e⟩ := q.normal
  let a : q.Leaf (M.side S) := ⟨M.side_summand h p,
    fun _ hv _ hw => q.radial_split h p d.swap hv hw,e⟩
  letI := a.atlas
  letI := a.manifold
  letI := a.speeds.tensor
  obtain ⟨_,_,⟨g⟩⟩ := (a.restricted h p).empty_roots a.realized
  have hc := (q.leaf_source h p d.swap c).image g.continuous g.toHomeomorph.isOpenMap
  apply orthogonal_eq_bot_iff.mp
  apply S.eq_bot_iff.mpr
  intro v hv
  exact congrArg S.subtype (hc.no_torus ⟨v,hv⟩)

end Orbit
end SymmetricPair
end
end PolarHeat
