/-
Translate the inverse exponential chart and recover coordinates from ambient derivatives.
-/
import PolarHeat.LeafOrigin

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

variable {D : Submodule ℝ T} {v w : T}

open Submodule

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

open Bundle Manifold
open scoped Manifold

variable [CompactSpace X]

def patch (a : D) : OpenPartialHomeomorph (q.piece D) D :=
  (l.transport a).symm.toHomeomorph.toOpenPartialHomeomorph.trans l.origin

theorem enters (a : D) (x : q.piece D) :
    x ∈ (l.patch a).source ↔ dist ((l.transport a).symm x) (q.base D) < l.d.r :=
  and_iff_right (Set.mem_univ _)

theorem inv (a : D) (u : D) : (l.patch a).symm u = l.transport a (q.param D u) := rfl

theorem patch_zero (x : q.piece D) : (l.patch (represent x)).symm 0 = x := by
  rw [l.inv,q.param_zero,l.centered]

theorem patch_mem (x : q.piece D) : x ∈ (l.patch (represent x)).source := by
  rw [l.enters,← (l.transport (represent x)).dist_eq,IsometryEquiv.apply_symm_apply,
    l.centered,dist_self]
  exact l.d.pos

theorem patch_at {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : D} {u : U} {c : U → q.piece D} (hc : c u ∈ (l.patch a).source)
    (hd : ContDiffAt ℝ ∞ (fun t => q.b (c t)) u) :
    ContDiffAt ℝ ∞ (l.patch a ∘ c) u := by
  have hs := l.smooth_recovery _ ((l.enters _ _).mp hc)
  have he (x : q.piece D) : q.b ((l.transport a).symm x) =
      M.travel (-a) (q.b x) := (l.embed (-a) x)
  rw [he] at hs
  have ht := hs.comp u ((M.travel (-a)).contDiff.contDiffAt.comp u hd)
  exact ht.congr_of_eventuallyEq (Eventually.of_forall (fun t => congrArg l.recover (he (c t))))

abbrev atlas : ChartedSpace D (q.piece D) where
  atlas := Set.range l.patch
  chartAt x := l.patch (represent x)
  mem_chart_source := l.patch_mem
  chart_mem_atlas x := ⟨represent x,rfl⟩

theorem center (x : q.piece D) : letI := l.atlas
    chartAt D x x = 0 := by
  letI := l.atlas
  have hs : (0:D) ∈ (l.patch (represent x)).target :=
    ⟨Metric.mem_ball_self l.d.pos,Set.mem_univ _⟩
  have he := (l.patch (represent x)).right_inv hs
  rw [l.patch_zero] at he
  exact he

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
