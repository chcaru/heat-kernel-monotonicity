/-
Integrating the C(X)-valued density over a time interval bounded away from zero gives a strongly differentiable family.
-/
import PolarHeat.HeatTrajectory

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

def path (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : ℝ → StrongDual ℝ C(X,ℝ)) (a r : ℝ) :=
  Vary.pack (field E μ A) (max a r)

def primitive (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : ℝ → StrongDual ℝ C(X,ℝ)) (a s : ℝ) :=
  ∫ r in a..a+s, path E μ A a r

include ev v

lemma Evolution.path_cont (hl : Positive l) (ha : 0 < a) :
    Continuous (path E μ A a) :=
  (ev.trajectory v hl).comp_continuous (continuous_const.max continuous_id')
    (fun _ => ha.trans_le (le_max_left _ _))

lemma Evolution.primitive_deriv (hl : Positive l) (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (primitive E μ A a) (Vary.pack (field E μ A) (a+s)) s := by
  have hc := ev.path_cont v hl ha
  have h := intervalIntegral.integral_hasDerivAt_right (a:=a) (b:=a+s)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show path E μ A a (a+s) = _ from congrArg (Vary.pack (field E μ A))
    (max_eq_right (le_add_of_nonneg_right hs.le : a ≤ a+s))] at h
  unfold primitive
  simpa only [one_smul,Function.comp_def] using! h.scomp s ((hasDerivAt_id' s).const_add a)

end
end PolarHeat.Riemann.Diffusion
