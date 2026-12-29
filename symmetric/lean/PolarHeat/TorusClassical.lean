/-
The usual heat kernel on the Riemannian lattice quotient, for all continuous initial data.
-/
import PolarHeat.TorusTrace
import PolarHeat.TorusEvolution
import PolarHeat.TorusVolume
import PolarHeat.WaveEquation
import PolarHeat.ClosedStrip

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


variable [ChartedSpace E (Flat (periods b))] [IsManifold 𝓘(ℝ,E) ∞ (Flat (periods b))]
    {f : Flat (periods b) → ℝ} {t : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma twice_lift [ChartedSpace E (Flat L)] (h : Atlas L) {g : Flat L → ℝ}
    (hg : ContDiff ℝ 2 (g ∘ proj L)) : Twice E g := by
  intro x
  apply (hg.contDiffAt (x := chartAt E x x)).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_target.mem_nhds
    ((chartAt E x).map_source (mem_chart_source E x))] with z hz
  exact congrArg g (h _ (chart_mem_atlas E x) hz)

omit [IsManifold 𝓘(ℝ,E) ∞ (Flat (periods b))] in
lemma spatial_data (h : Atlas (periods b)) (hf : Continuous f) (ht : 0 < t) :
    Twice E (action (law b) (heat b) f t) := by
  apply twice_lift h
  rw [solution_formula b hf ht]
  exact (evolved b f).twice ht

lemma evolution (h : Atlas (periods b)) (hf : Continuous f) (ht : 0 < t)
    (x : Flat (periods b)) :
    letI := h.tensor
    HasDerivAt (fun s => action (law b) (heat b) f s x)
      (laplacian E (action (law b) (heat b) f t) x) t := by
  letI := h.tensor
  rw [h.chart_laplace,solution_formula b hf ht]
  apply ((evolved b f).heat_equation (frame E x) (h.parseval x) (dispersion b f)
    ht (chartAt E x x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [← solution_formula b hf hs,Function.comp_apply,
    h.section_proj (chart_mem_atlas E x) (mem_chart_source E x)]

theorem classical (h : Atlas (periods b)) :
    letI := h.tensor
    HeatKernel E (law b) (heat b) := by
  letI := h.tensor
  haveI := FlatLaw.compact (periods b)
  have k := kernel b
  have u := uniform b
  refine ⟨volume_law b h,k.joint,fun f hf =>
    ⟨?_,fun _ => spatial_data b h hf,fun _ => evolution b h hf⟩⟩
  exact (u.closed_strip k ((control b).error k one_pos u (tail b)) hf).continuousOn

end
end PolarHeat.Riemann.Torus
