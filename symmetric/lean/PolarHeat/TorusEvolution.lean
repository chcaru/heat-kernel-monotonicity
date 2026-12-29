/-
Heat evolution of continuous data lifts to an explicit spectrum with exact squared rates.
-/
import PolarHeat.TorusLaw
import PolarHeat.FlatExpansion
import PolarHeat.WaveConvolution
import PolarHeat.ClassicalHeat

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


open Module FlatLaw Harmonic
open scoped ENNReal Pointwise

variable [FiniteDimensional ℝ E] {n : ℕ} (b : Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))]


variable {f : Flat (periods b) → ℝ} {t : ℝ}

def evolved (f : Flat (periods b) → ℝ) : Spectrum E (Fin n → ℤ) :=
  (expansion b).average (f ∘ proj (periods b)) (regionLaw b)

omit [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))] in
lemma dispersion (f : Flat (periods b) → ℝ) (i : Fin n → ℤ) :
    (evolved b f).rate i = ‖(evolved b f).freq i‖ ^ 2 := by
  change eig b i = ‖-((2*Real.pi) • frequency b i)‖ ^ 2
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),eig]
  ring

lemma projection_law : law b = (regionLaw b).map (proj (periods b)) := by
  apply Measure.ext
  intro A hA
  rw [preimage_measure b hA,Measure.map_apply (projection (periods b)).continuous.measurable hA]

theorem solution_formula (hf : Continuous f) (ht : 0 < t) :
    action (law b) (heat b) f t ∘ proj (periods b) = (evolved b f).profile t := by
  funext x
  let p := proj (periods b)
  have hp := (projection (periods b)).continuous
  have hc : Continuous (fun y => heat b t (p x) y * f y) :=
    ((kernel b).row ht (p x)).regular.mul hf
  rw [Function.comp_apply,action,if_neg ht.ne',projection_law,
    integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
    evolved,Spectrum.average_profile _ _ (on_region b (hf.comp hp)) ht,as_theta b ht]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_apply,heat,flatHeat,p]
  rw [descended_eq (flat_periodic _ t) (map_sub (proj (periods b)) y x)]

end
end PolarHeat.Riemann.Torus
