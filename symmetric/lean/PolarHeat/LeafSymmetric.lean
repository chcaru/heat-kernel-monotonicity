/-
Every factor is compact, connected, and globally symmetric for its intrinsic Riemannian metric.
-/
import PolarHeat.LeafReflection
import PolarHeat.LeafDistance
import PolarHeat.IsometrySmooth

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

open Riemann

include l in
theorem compact : CompactSpace (q.piece D) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall q.o).mp isCompact_univ.isBounded
  rw [← isCompact_univ_iff]
  apply (isCompact_closedBall (0:D) r |>.image (q.param_cont D)).of_isClosed_subset
    isClosed_univ
  intro x _
  obtain ⟨v,hv,he,hn⟩ := l.shortest x
  refine ⟨⟨v,hv⟩,?_,Subtype.ext he⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖v‖ ≤ _
  rw [hn,dist_comm]
  exact hr (Set.mem_univ _)

omit [FiniteDimensional ℝ T] in
theorem connected (q : M.Orbit X) (D : Submodule ℝ T) : ConnectedSpace (q.piece D) := by
  have hs : Function.Surjective (q.param D) := by
    intro y
    obtain ⟨v,hv,he⟩ := y.property
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  exact hs.connectedSpace (q.param_cont D)

theorem negative (x : q.piece D) : letI := l.atlas
    (chartAt D (l.flip x x) ∘ l.flip x ∘ (chartAt D x).symm) =ᶠ[𝓝 (0:D)] (fun v => -v) := by
  letI := l.atlas
  rw [l.flip_self]
  filter_upwards [Metric.ball_mem_nhds (0:D) l.d.pos] with v hv
  change l.patch (represent x) (l.flip x (l.transport (represent x) (q.param D v))) = -v
  rw [l.flip_model]
  exact (l.patch (represent x)).right_inv
    ⟨by change -v ∈ Metric.ball 0 l.d.r; simpa [Metric.mem_ball] using hv,Set.mem_univ _⟩

theorem realized : letI := l.atlas
    letI := l.manifold
    letI := l.speeds.tensor
    Symmetric D (q.piece D) := by
  letI := l.atlas
  letI := l.manifold
  letI := l.speeds.tensor
  haveI := l.speeds.smooth_tensor
  haveI := l.distance
  refine ⟨l.compact,connected q D,l.manifold,l.speeds.smooth_tensor,
    l.speeds.continuous_tensor,l.distance,fun x => ?_⟩
  have he : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (l.flip x) := isometry_smooth (l.flip x)
  refine ⟨l.flip x,l.flip_self x,l.flip_twice x,he,fun v => ?_⟩
  rw [mfderiv,if_pos ((he x).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (chartAt D (l.flip x x) ∘ l.flip x ∘ (chartAt D x).symm)
    (chartAt D x x) v = _
  rw [l.center,(l.negative x).fderiv_eq,show fderiv ℝ (fun v : D => -v) 0 =
    -(ContinuousLinearMap.id ℝ _) from (hasFDerivAt_id _).neg.fderiv]
  rfl

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
