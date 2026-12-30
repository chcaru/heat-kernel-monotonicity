/-
The simultaneous quotient distance is exactly the Riemannian length distance, including ties.
-/
import PolarHeat.SphereMotion
import PolarHeat.RoundSpeeds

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

include h in
omit [FiniteDimensional ℝ E] in
theorem representative (a : Pair E) (y : X) :
    ∃ b, p b = y ∧ dist (p a) y ^ 2 = pairCost r ρ a b := by
  obtain ⟨b,rfl⟩ := h.onto y
  rw [h.formula]
  rcases le_total (pairCost r ρ a b) (pairCost r ρ a (anti b)) with he|he
  · exact ⟨b,rfl,min_eq_left he⟩
  exact ⟨anti b,h.identify _,min_eq_right he⟩

theorem distance :
    letI := s.atlasFor h
    letI := s.manifold h
    letI := (s.speeds h).tensor
    IsRiemannianManifold 𝓘(ℝ,Two F) X := by
  letI := s.atlasFor h
  letI := s.manifold h
  letI := (s.speeds h).tensor
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := h.onto x
  obtain ⟨b,rfl,he⟩ := representative h a y
  obtain ⟨c,hc,hc',dc,hc₁⟩ := s.across a.1 b.1
  obtain ⟨d,hd,hd',dd,hd₁⟩ := s.across a.2 b.2
  let γ := fun t => (c t,d t)
  have hu : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Two F) ∞ (p ∘ γ) :=
    fun _ => s.lifted h dc.contDiffAt dd.contDiffAt
  refine le_antisymm ((s.speeds h).lower _ _)
    ((s.speeds h).upper (c := p ∘ γ) (by simp [γ,hc,hd]) (by simp [γ,hc',hd'])
      (hu.of_le (by simp)).contMDiffOn ?_)
  intro t _
  obtain ⟨v,hv,h₁⟩ := hc₁ t
  obtain ⟨w,hw,h₂⟩ := hd₁ t
  have hh := h.speed (c := γ) hv hw
  rw [h₁,h₂] at hh
  rw [he,pairCost,arc,arc,mul_pow,mul_pow]
  exact hh
end Frames
end
end PolarHeat.Round
