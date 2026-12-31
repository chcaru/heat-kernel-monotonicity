/-
Compare charts in two possibly different model spaces along a Riemannian covering. Their dimensions agree along the covering.
-/
import PolarHeat.RiemannianCover
import PolarHeat.ChartJacobian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

variable (E F p) in
def coordinates (x : X) (y : Y) : E → F :=
  chartAt F y ∘ p ∘ (chartAt E x).symm

variable (E F p) in
def overlap (x : X) (y : Y) : Set E :=
  (chartAt E x).target ∩ (p ∘ (chartAt E x).symm) ⁻¹' (chartAt F y).source

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)] in
theorem center (p : X → Y) (x : X) :
    coordinates E F p x (p x) (chartAt E x x) = chartAt F (p x) (p x) := by
  simp only [coordinates,Function.comp_apply,(chartAt E x).left_inv (mem_chart_source E x)]

include c

theorem rank (x : X) : Module.finrank ℝ E = Module.finrank ℝ F := by
  let A := c.2.2.1.mfderivToContinuousLinearEquiv (by simp) x
  exact A.toLinearEquiv.finrank_eq

theorem domain (x : X) (y : Y) : IsOpen (overlap E F p x y) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hs := (chartAt E x).symm.continuousAt hz.1
  exact inter_mem ((chartAt E x).open_target.mem_nhds hz.1)
    ((c.2.1.continuous.continuousAt.comp hs).preimage_mem_nhds
      ((chartAt F y).open_source.mem_nhds hz.2))

end RiemannianCover
end
end PolarHeat.Riemann
