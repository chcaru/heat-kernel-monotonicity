/-
Smooth overlaps and the globally smooth exponential in each tangent factor.
-/
import PolarHeat.LeafAtlas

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

omit [CompactSpace X] in
theorem smooth_model (a : D) :
    ContDiff ℝ ∞ (fun v : D => q.b (l.transport a (q.param D v))) := by
  simp only [l.model]
  exact (M.travel a).contDiff.comp (M.smooth_point.comp D.subtypeL.contDiff)

theorem manifold : letI := l.atlas
    IsManifold 𝓘(ℝ,D) ∞ (q.piece D) := by
  letI := l.atlas
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ v hv
  exact (l.patch_at (a := b) (u := v) (c := fun z => l.transport a (q.param D z))
    hv.1.2 (l.smooth_model a).contDiffAt).contDiffWithinAt

theorem smooth_of_embed {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c : U → q.piece D} (hc : Continuous c) (hd : ContDiff ℝ ∞ (fun t => q.b (c t))) :
    letI := l.atlas
    ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,D) ∞ c := by
  letI := l.atlas
  intro z
  rw [contMDiffAt_iff]
  exact ⟨hc.continuousAt,(l.patch_at (c := c) (l.patch_mem (c z)) hd.contDiffAt).contDiffWithinAt⟩

theorem smooth_shift (a : D) :
    letI := l.atlas
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (l.transport a ∘ q.param D) :=
  l.smooth_of_embed ((l.transport _).continuous.comp (q.param_cont _)) (l.smooth_model a)

theorem smooth_param : letI := l.atlas
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (q.param D) := by
  apply l.smooth_of_embed (q.param_cont D)
  change ContDiff ℝ ∞ (fun t : D => q.b (q.exp t))
  simp only [q.image]
  exact M.smooth_point.comp D.subtypeL.contDiff

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
