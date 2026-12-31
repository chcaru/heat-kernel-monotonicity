/-
The weak time increment equals the integrated density paired against the Laplacian of a fixed test.
-/
import PolarHeat.TestingDensities
import PolarHeat.TimePairing

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

variable {a b s : ℝ}
include v ev

theorem Evolution.test_increment (hl : Positive l) (ha : 0 < a) (hab : a ≤ b)
    (hs : s ∈ Set.Icc a b) {W : X → C(Set.Icc a b,ℝ)} (hw : Continuous W)
    (e : ∀ y i, W y i = field E μ A (i:ℝ) y) (g : domain E X) :
    A s g.val - A a g.val =
      ∫ y, timeInt ⟨Set.projIcc a b hab,continuous_projIcc⟩ a s (W y) * generator E X g y ∂μ := by
  have ht : Set.Icc a s ⊆ Set.Ici 0 := fun _ h => ha.le.trans h.1
  have hi := (ev.weak (generator E X g)).mono ht
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((ev.weak g.val).mono ht) (f':=fun t => A t (generator E X g))
    (fun _ h => ev.derivative (ha.trans h.1) g)
    (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hs.1]))
  rw [← hh,time_pair _ _ _ hw]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hs.1] at hr
  have hr' : r ∈ Set.Icc a b := ⟨hr.1,hr.2.trans hs.2⟩
  have h := ev.density v hl (ha.trans_le hr.1) (generator E X g)
  simpa only [ContinuousMap.coe_mk,Set.projIcc_of_mem _ hr',e] using h

end
end PolarHeat.Riemann.Diffusion
