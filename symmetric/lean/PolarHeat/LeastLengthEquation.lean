/-
Compare with every C¹ competitor with the same endpoints, without invoking distance in the minimizing condition.
-/
import PolarHeat.SmoothShortestExtension

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

open IntervalChart
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def Minimizing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (γ : ℝ → X) : Prop :=
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ ∧
    (∀ c, equation (chartForm (γ c)) (chartAt E (γ c) ∘ γ) c) ∧
    ∀ η : ℝ → X, η 0 = γ 0 → η 1 = γ 1 → ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 η I →
      pathELength 𝓘(ℝ,E) γ 0 1 ≤ pathELength 𝓘(ℝ,E) η 0 1

theorem least_length : Minimizing E γ ↔ Shortest E γ := by
  constructor
  · rintro ⟨hc,hg,he⟩
    refine ⟨⟨hc.continuous,hg⟩,?_⟩
    rw [IsRiemannianManifold.out («I»:=𝓘(ℝ,E))]
    refine le_antisymm ?_ (riemannianEDist_le_pathELength
      (hc.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).contMDiffOn rfl rfl zero_le_one)
    by_contra! h
    obtain ⟨η,ha,hb,hη,hlt⟩ := exists_lt_of_riemannianEDist_lt h
    exact hlt.not_ge (he η ha hb hη)
  intro h
  refine ⟨smooth (shortest.mp h).1,h.1.2,?_⟩
  intro η ha hb hη
  rw [h.2,IsRiemannianManifold.out («I»:=𝓘(ℝ,E))]
  exact riemannianEDist_le_pathELength hη ha hb zero_le_one

end Affine

end
end PolarHeat.Riemann
