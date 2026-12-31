/-
Density transformation on an injective patch of a Riemannian cover.
-/
import PolarHeat.CoverChartDerivative
import PolarHeat.ChartJacobian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

include c

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem jacobian {s : Set E} (hs : MeasurableSet s)
    (ho : s ⊆ overlap E F p x y) (hi : InjOn (coordinates E F p x y) s) :
    ∫⁻ w in coordinates E F p x y '' s, ENNReal.ofReal (density F y w) =
      ∫⁻ z in s, ENNReal.ofReal (density E x z) := by
  let P := coordinates E F p x y
  have hd := c.rank x
  rw [change_of_variables hd hs (fun z hz => (c.regular_chart (ho hz)).differentiableAt (by simp))
    hi]
  apply setLIntegral_congr_fun hs
  intro z hz
  have he : density E x z = |(relative hd (fderiv ℝ P z)).det| * density F y (P z) :=
    density_transform (G:=chartForm x z) (H:=chartForm y (P z)) hd (fderiv ℝ P z) (fun a b => (c.maps_metric (ho hz) a b).symm)
  dsimp only
  rw [he,ENNReal.ofReal_mul (abs_nonneg _)]

end RiemannianCover
end
end PolarHeat.Riemann
