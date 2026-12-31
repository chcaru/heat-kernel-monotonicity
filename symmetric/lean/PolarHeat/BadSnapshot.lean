/-
At every positive time which is not good there is an open interval of strict increase inside a minimizing segment.
-/
import PolarHeat.OpenSlopeInterval
import PolarHeat.LeastLengthTests
import PolarHeat.LeviHeatEquation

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

open Levi

theorem bad {o : X} {u : ℝ → X → ℝ} (ht : 0 < t)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 (u t)) :
    ¬ Good E o u t ↔
      ∃ γ : ℝ → X, γ 0 = o ∧ Minimizing E γ ∧ γ 1 ≠ o ∧
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
          ∀ v ∈ Set.Ioo a b, ∃ d, 0 < d ∧ HasDerivAt (u t ∘ γ) d v := by
  have hd (g : ℝ → X) (hg : Minimizing E g) : ContDiff ℝ 1 (u t ∘ g) :=
    contMDiff_iff_contDiff.mp (hu.comp (hg.1.of_le (by simp)))
  constructor
  · intro hn
    have he : ∃ g : ℝ → X, g 0 = o ∧ Minimizing E g ∧ ¬AntitoneOn (u t ∘ g) I := by
      by_contra! ha
      exact hn ⟨ht,ha⟩
    obtain ⟨g,ho,hg,ha⟩ := he
    refine ⟨g,ho,hg,?_,(slope_test (hd g hg)).mp ha⟩
    intro h
    have hs := (shortest.mp (least_length.mp hg)).2
    apply ha
    intro a ha b hb _
    have he := hs a ha b hb
    rw [ho,h,dist_self,mul_zero] at he
    exact le_of_eq (congrArg (u t) (dist_eq_zero.mp he).symm)
  · rintro ⟨g,ho,hg,_,hb⟩ hh
    exact (slope_test (hd g hg)).mpr hb (hh.2 g ho hg)

end Affine
end
end PolarHeat.Riemann
