/-
The simultaneous antipodal quotient with the stated distance has a smooth symmetric realization.
-/
import PolarHeat.RoundInvolutions
import PolarHeat.SymmetricManifold

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Projection r ρ p)

variable [Nonempty (UnitVec F)] [Nonempty X]

include s h in
omit [FiniteDimensional ℝ F] in
theorem connected : ConnectedSpace X := by
  letI := s.atlasFor h
  haveI : PathConnectedSpace X := by
    refine ⟨inferInstance,?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := h.onto x
    obtain ⟨b,rfl⟩ := h.onto y
    obtain ⟨c,hc,hc',dc,_⟩ := s.across a.1 b.1
    obtain ⟨d,hd,hd',dd,_⟩ := s.across a.2 b.2
    let γ := fun t => (c t,d t)
    have hu : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Two F) ∞ (p ∘ γ) :=
      fun _ => s.lifted h dc.contDiffAt dd.contDiffAt
    exact ⟨⟨⟨_,hu.continuous.comp continuous_subtype_val⟩,by simp [γ,hc,hd],
      by simp [γ,hc',hd']⟩⟩
  infer_instance

theorem realized :
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    Riemann.Symmetric (Two F) X := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  have hc : IsCompact {x : E | ‖x‖ = 1} := by
    simpa [Metric.sphere] using isCompact_sphere (0:E) 1
  haveI : CompactSpace (UnitVec E) := isCompact_iff_compactSpace.mp hc
  exact {
    compact := h.onto.compactSpace h.continuous
    connected := s.connected h
    manifold := s.manifold h
    tensor := (s.speeds h).smooth_tensor
    continuous := (s.speeds h).continuous_tensor
    distance := s.distance h
    symmetries := s.symmetries h }
end Frames
end
end PolarHeat.Round
