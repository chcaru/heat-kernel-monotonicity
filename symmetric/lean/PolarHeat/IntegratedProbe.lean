/-
Integration against a continuous test commutes with the bounded functional. Symmetry exchanges the variables.
-/
import PolarHeat.WeightedProbe

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def sweep (μ : Measure X) (d t : ℝ) (f : C(X,ℝ)) : C(X,ℝ) :=
  ∫ y, f y • probe d t y ∂μ

def sample (d t : ℝ) (l : StrongDual ℝ C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun y => l (probe d t y),l.continuous.comp (probe_continuous _ _)⟩

lemma integrable_probe (d t : ℝ) (f : C(X,ℝ)) :
    Integrable (fun y => f y • probe d t y) μ :=
  (f.continuous.smul (probe_continuous _ _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sweep_apply (d t : ℝ) (f : C(X,ℝ)) (x : X) :
    sweep μ d t f x = functional μ 1 (f * probe d t x) := by
  rw [sweep,ContinuousMap.integral_apply (integrable_probe d t f),mean]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => congrArg (f y * ·) (probe_comm d t y x)

theorem observe_sweep (d t : ℝ) (f : C(X,ℝ)) :
    l (sweep μ d t f) = functional μ f (sample d t l) := by
  rw [sweep,← l.integral_comp_comm (integrable_probe d t f),apply_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ => map_smul l _ _)

end
end PolarHeat.Riemann.Diffusion
