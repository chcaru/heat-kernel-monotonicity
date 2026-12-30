/-
Apply the geometric tests to precisely the factors constructed by the period decomposition.
-/
import PolarHeat.BlockGeometry
import PolarHeat.LockedJoint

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

include d in
theorem sector_realizes (i : Piece (M.roots h) (M.periods h)) :
    Realizes (q.piece (M.side i.val)) (rootsIn (M.roots h) i.val) (periodsIn (M.periods h) i.val) := by
  obtain ⟨e⟩ := q.normal
  have p := M.partition h d i
  let a : q.Leaf (M.side i.val) := ⟨M.side_summand h p,
    fun _ hv _ hw => q.radial_split h p (d.projected i) hv hw,e⟩
  letI := a.atlas
  letI := a.manifold
  letI := a.speeds.tensor
  exact ⟨M.side i.val,inferInstance,inferInstance,inferInstance,a.atlas,
    a.speeds.tensor,a.realized,⟨a.restricted h p⟩⟩

include d c in
theorem sector_allowed (a : BlockGeometry) (i : Piece (M.roots h) (M.periods h)) :
    Dichotomy (q.piece (M.side i.val)) (Allowed (q.piece (M.side i.val))) := by
  haveI : Nonempty (q.piece (M.side i.val)) := ⟨q.base _⟩
  haveI : Nonempty X := ⟨q.o⟩
  haveI := (M.metric_product h d q).factor_compact i
  have r := q.sector_realizes h d i
  rcases d.factors i.val i.2 with he|⟨j,hj⟩|⟨j,k,hjk,he,_⟩
  · exact Allowed.weaken Or.inl (r.euclidean c he)
  · exact r.connected a c hj
  apply Allowed.yes
  right
  left
  have hp := d.projected i
  rw [he] at hp ⊢
  exact q.paired_joint h c.periods hjk hp

end Orbit
end SymmetricPair
end
end PolarHeat
