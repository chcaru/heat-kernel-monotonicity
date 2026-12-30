/-
Translated shortest rays give equality of intrinsic distance and the subspace metric.
-/
import PolarHeat.LeafSpeeds
import PolarHeat.OrbitRays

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
omit [CompactSpace X] in
theorem between (x y : q.piece D) :
    ∃ a v : D, l.transport a (q.param D 0) = x ∧ l.transport a (q.param D v) = y ∧
      ‖v‖ = dist x y := by
  let a := represent x
  obtain ⟨v,hv,he,hd⟩ := l.shortest ((l.transport a).symm y)
  refine ⟨a,⟨v,hv⟩,by rw [q.param_zero];exact l.centered x,?_,?_⟩
  · exact (congrArg (l.transport a) (Subtype.ext he)).trans ((l.transport a).apply_symm_apply y)
  change ‖v‖ = _
  rw [hd]
  change dist (q.base D) ((l.transport a).symm y) = _
  rw [← (l.transport a).dist_eq,IsometryEquiv.apply_symm_apply,l.centered]

theorem upper (x y : q.piece D) :
    letI := l.atlas
    letI := l.manifold
    letI := l.speeds.tensor
    riemannianEDist 𝓘(ℝ,D) x y ≤ edist x y := by
  letI := l.atlas
  letI := l.manifold
  letI := l.speeds.tensor
  obtain ⟨a,v,hx,hy,he⟩ := l.between x y
  let c := fun t : ℝ => l.transport a (q.param D (t • v))
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ c :=
    (l.smooth_shift a).comp (show ContDiff ℝ ∞ (fun t : ℝ => t • v) by fun_prop).contMDiff
  refine l.speeds.upper (c := c) (by simpa [c] using hx) (by simpa [c] using hy)
    (hc.of_le (by simp)).contMDiffOn ?_
  intro t _
  simp only [c,IsometryEquiv.dist_eq,← he]
  exact (q.param_ray v).ratio t

theorem distance :
    letI := l.atlas
    letI := l.manifold
    letI := l.speeds.tensor
    IsRiemannianManifold 𝓘(ℝ,D) (q.piece D) := by
  letI := l.atlas
  letI := l.manifold
  letI := l.speeds.tensor
  exact ⟨fun x y => le_antisymm (l.speeds.lower x y) (l.upper x y)⟩

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
