/-
Construct a factor atlas with explicit exponential projections for any separated orbit.
-/
import PolarHeat.AssembledFlat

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

variable [CompactSpace X]

set_option maxHeartbeats 600000 in
theorem marked_product : Nonempty (MarkedProduct X (M.roots h) (M.periods h)
    (fun x : F => q.exp x)) := by
  refine ⟨⟨d,fun i => q.piece (M.side i.val),fun _ => inferInstance,
    fun i => M.leafChart h q i.val,?_,M.metric_product h d q,M.factorChart h d q⟩⟩
  intro i
  have p := M.partition h d i
  obtain ⟨e⟩ := q.normal
  let a : q.Leaf (M.side i.val) := ⟨M.side_summand h p,
    fun _ hv _ hw => q.radial_split h p (d.projected i) hv hw,e⟩
  letI := a.atlas
  letI := a.manifold
  letI := a.speeds.tensor
  exact ⟨M.side i.val,inferInstance,inferInstance,inferInstance,a.atlas,
    a.speeds.tensor,a.realized,a.restricted h p,rfl⟩
end SymmetricPair
end
end PolarHeat
