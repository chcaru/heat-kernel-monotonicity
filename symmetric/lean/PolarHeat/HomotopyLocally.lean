/-
Path classes vary locally constantly. Equality of two classes stays clopen when the common target moves.
-/
import PolarHeat.SmallMotion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.ContinuousMap.Compact

open Filter Topology Set Function
open scoped Topology unitInterval

namespace PolarHeat
noncomputable section

variable {X : Type} [MetricSpace X] {Z : Type} [TopologicalSpace Z] {x y : X}

namespace SmallMotion

variable (m : SmallMotion X)
include m

open Path.Homotopic.Quotient

theorem locally (a : Z → Path x y) (h : Continuous (fun z : Z × I => a z.1 z.2)) :
    IsLocallyConstant (fun z => Path.Homotopic.Quotient.mk (a z)) := by
  let f : Z → C(I,X) := fun z => (a z).toContinuousMap
  have hc : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f h
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto z) m.r m.pos] with v hv
  have he : Path.Homotopic.Quotient.mk (a v) = Path.Homotopic.Quotient.mk (a z) := Path.Homotopic.Quotient.eq.mpr (m.close _ _
    (fun t => ((ContinuousMap.dist_lt_iff m.pos).mp hv t).le))
  change Path.Homotopic.Quotient.mk (a v) ∈ s
  rwa [he]

omit m in
theorem loop_iff (a b : Path x y) :
    Path.Homotopic.Quotient.mk (a.trans b.symm) = Path.Homotopic.Quotient.refl x ↔ a.Homotopic b := by
  rw [mk_trans,mk_symm,← Path.Homotopic.Quotient.eq]
  constructor
  · intro h
    have e := congrArg (fun c => Path.Homotopic.Quotient.trans c (Path.Homotopic.Quotient.mk b)) h
    rwa [trans_assoc,symm_trans,trans_refl,refl_trans] at e
  intro h
  rw [h,trans_symm]

theorem clopen {e : Z → X} (a b : ∀ z, Path x (e z))
    (ha : Continuous (fun z : Z × I => a z.1 z.2)) (hb : Continuous (fun z : Z × I => b z.1 z.2)) :
    IsClopen {z | (a z).Homotopic (b z)} := by
  have h := (m.locally (fun z => (a z).trans (b z).symm)
    (Path.trans_continuous_family a ha _ (Path.symm_continuous_family b hb))).isClopen_fiber (Path.Homotopic.Quotient.refl x)
  simpa only [loop_iff] using h

end SmallMotion
end
end PolarHeat
