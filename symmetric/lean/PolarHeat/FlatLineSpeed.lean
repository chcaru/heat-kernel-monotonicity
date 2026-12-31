/-
Read the speed on a straight line from the differential of the immersion.
-/
import PolarHeat.AffineMetricSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem line_speed (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f) (a v : V) {d : ℝ}
    (hg : Geodesic d (fun t : ℝ => f (t • v + a))) :
    ‖mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f a v‖ = d := by
  let c := fun t : ℝ => t • v + a
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).add_const a
  have ha : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) c 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr hc.differentiableAt
  have hh := mfderiv_comp 0 ((hf _).mdifferentiableAt (by simp)) ha
  rw [mfderiv_eq_fderiv,hc.hasFDerivAt.fderiv] at hh
  have he : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (f ∘ c) 0 1‖ = d := Affine.velocity hg 0
  rw [hh] at he
  change ‖mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f (c 0) ((1:ℝ) • v)‖ = d at he
  rw [one_smul] at he
  let Q : V → ℝ := fun z => ‖mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f z v‖
  exact (congrArg Q (show a = c 0 by simp [c])).trans he

end
end PolarHeat.Riemann
