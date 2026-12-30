/-
Separate the diagonal value and spatial slope estimates used for moving heat sources.
-/
import PolarHeat.GaussianInput

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

namespace Bridge

def DiagonalValue (T : Transvection M) (K : ℝ → X → X → ℝ) :=
  ∃ d A : ℝ, 0 < A ∧ Tendsto (fun t : ℝ => t^d * K t T.pole T.pole)
    (𝓝[>] 0) (𝓝 A)

def SpeedComparison (G : ℝ → V → ℝ) :=
  ∃ r > (0:ℝ), ∀ m > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Set.Ioo 0 δ, ∀ u ∈ Set.Ioo 0 δ,
    ∀ x : V, ‖x‖ < r → ∃ A : V →L[ℝ] ℝ,
      HasFDerivAt (fun y => 4*t * log (G t y) - 4*u * log (G u y)) A x ∧ ‖A‖ < m

end Bridge
end
end PolarHeat
