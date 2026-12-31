/-
All geodesics shorter than one common radius are minimizing.
-/
import PolarHeat.UniqueVelocity
import PolarHeat.MetricReflections
import PolarHeat.ThroughTangent
import PolarHeat.CentralFibers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

attribute [local instance] tangentFinite

open Metric Set

include R h in
theorem short_distance (x : X) :
    ∃ r > (0:ℝ), ∀ (γ : ℝ → X) (d : ℝ), Geodesic d γ → d < r → dist (γ 0) (γ 1) = d := by
  obtain ⟨r,hr,_,hk⟩ := (R.orbit h x).short
  refine ⟨r,hr,fun γ d hg hd => ?_⟩
  obtain ⟨e,_,he⟩ := R.transitive (γ 0) x
  have hf : Geodesic d (e ∘ γ) := by
    intro t
    obtain ⟨a,ha,ht⟩ := hg t
    exact ⟨a,ha,fun u hu v hv => (e.dist_eq _ _).trans (ht u hu v hv)⟩
  obtain ⟨w,hw⟩ := R.tangent_germ h x hf he
  have hz : (e ∘ γ) 0 = R.Exp h x ((0:ℝ) • w) := by simp [he,R.Exp_zero]
  have hq := R.geodesic h x w
  have hs := hf.speed_unique hq hz hw
  have hm := hf.continue (hs.symm ▸ hq) R.metric hz hw
  rw [one_smul] at hm
  rw [← e.dist_eq,he,show e (γ 1) = _ from hm,hs]
  exact hk w (hs ▸ hd)

end Reflections
end
end PolarHeat.Riemann
