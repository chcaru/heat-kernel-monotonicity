/-
Identify the intrinsically measured differential and its orthonormal initial frame.
-/
import PolarHeat.LeafDistance
import PolarHeat.VariationSpeed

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

theorem differential (u v : D) :
    letI := l.atlas
    letI := l.manifold
    letI := l.speeds.tensor
    ‖mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (q.param D) u v‖^2 = ‖l.d.velocityMap u v‖^2 := by
  letI := l.atlas
  letI := l.manifold
  letI := l.speeds.tensor
  haveI := l.speeds.smooth_tensor
  haveI := l.distance
  have hd : HasDerivAt (fun t : ℝ => (u:T) + t • (v:T)) (v:T) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (v:T)).const_add (u:T)
  have ht := l.d.velocity_limit hd
  rw [zero_smul,add_zero] at ht
  exact tendsto_nhds_unique (variation_speed (a := u) l.smooth_param v) ht

theorem initial :
    letI := l.atlas
    letI := l.manifold
    letI := l.speeds.tensor
    ∃ A : D ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,D) (q.param D 0),
      ∀ v, mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (q.param D) 0 v = A v := by
  letI := l.atlas
  letI := l.manifold
  letI := l.speeds.tensor
  apply initial_isometry
  intro w
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l.differential,Submodule.coe_zero,l.d.velocity_zero]
  rfl

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
