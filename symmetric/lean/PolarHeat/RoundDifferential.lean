/-
Identify the squared differential and the orthonormal initial map after projection.
-/
import PolarHeat.RoundExponential
import PolarHeat.VariationSpeed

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

variable [Nonempty (UnitVec F)]

lemma differential (a : Pair E) (z v : Two F) :
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    ‖mfderiv 𝓘(ℝ,Two F) 𝓘(ℝ,Two F) (p ∘ s.great r ρ a) z v‖^2 =
      s.distortion r a.1 z.fst v.fst + s.distortion ρ a.2 z.snd v.snd := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  haveI := (s.speeds h).smooth_tensor
  haveI := s.distance h
  obtain ⟨u,hu,h₁⟩ := s.lift_derivative h.pos a.1 z.fst v.fst
  obtain ⟨w,hw,h₂⟩ := s.lift_derivative h.right a.2 z.snd v.snd
  have ht := h.speed (c := fun t : ℝ => s.great r ρ a (z+t • v)) hu hw
  simp only [zero_smul,add_zero,zero_add,h₁,h₂] at ht
  exact tendsto_nhds_unique (variation_speed (a := z) (s.great_smooth h a) v) ht

theorem initial (a : Pair E) :
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    ∃ A : Two F ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,Two F) ((p ∘ s.great r ρ a) 0),
      ∀ w, mfderiv 𝓘(ℝ,Two F) 𝓘(ℝ,Two F) (p ∘ s.great r ρ a) 0 w = A w := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  apply initial_isometry
  intro v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [s.differential h,WithLp.prod_norm_sq_eq_of_L2]
  simp [distortion,s.at_origin]
end Frames
end
end PolarHeat.Round
