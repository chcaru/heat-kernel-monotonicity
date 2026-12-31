/-
The extended Riemannian path distance between two points of a component is exactly their intrinsic distance in that component.
-/
import PolarHeat.ComponentPaths

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace Y]
    [IsRiemannianManifold 𝓘(ℝ,E) Y]

open Function Set

theorem extended (a b : Y) :
    riemannianEDist 𝓘(ℝ,E) (p a) (p b) = edist a b := by
  letI : Nonempty Y := ⟨a⟩
  apply le_antisymm
  · rw [IsRiemannianManifold.out («I» := 𝓘(ℝ,E))]
    by_contra! ht
    obtain ⟨γ,ha,hb,hc,hl⟩ := exists_lt_of_riemannianEDist_lt ht
    have hh := (h.smooth.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp_contMDiffOn hc
    rw [← h.tangent.length hc] at hl
    exact hl.not_ge (riemannianEDist_le_pathELength hh (congrArg p ha) (congrArg p hb) zero_le_one)
  by_contra! ht
  obtain ⟨γ,ha,hb,hc,hl,_⟩ := exists_lt_locally_constant_of_riemannianEDist_lt ht zero_lt_one
  obtain ⟨hs,he⟩ := h.lifts (by rw [ha];exact mem_range_self _) hc
  have h₀ : (invFun p ∘ γ) 0 = a := by
    rw [comp_apply,ha,leftInverse_invFun h.embedding.injective]
  have h₁ : (invFun p ∘ γ) 1 = b := by
    rw [comp_apply,hb,leftInverse_invFun h.embedding.injective]
  apply hl.not_ge
  rw [IsRiemannianManifold.out («I» := 𝓘(ℝ,E))]
  have hh := riemannianEDist_le_pathELength hs.contMDiffOn h₀ h₁ zero_le_one
  rwa [← h.tangent.length hs.contMDiffOn,he] at hh

theorem finite (a b : Y) :
    (riemannianEDist 𝓘(ℝ,E) (p a) (p b)).toReal = dist a b := by
  rw [h.extended,edist_dist,ENNReal.toReal_ofReal dist_nonneg]

end Part

end Components
end
end PolarHeat.Riemann
