/-
Compatibility of the coordinate densities on arbitrary overlaps, including a chart with disconnected domain.
-/
import PolarHeat.OverlapTensorLaw
import PolarHeat.VolumeOverlap

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]

open Geometry Change
namespace Components
variable {x y : X} {z : E}

open scoped ENNReal

theorem overlap_jacobian [MeasurableSpace E] [BorelSpace E] {s : Set E} (hs : MeasurableSet s)
    (ho : s ⊆ (Levi.overlap E x y).source) :
    ∫⁻ w in Levi.overlap E x y '' s, ENNReal.ofReal (density E y w) =
      ∫⁻ z in s, ENNReal.ofReal (density E x z) := by
  let P := Levi.overlap E x y
  have hd : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  rw [change_of_variables hd hs (fun z hz => (overlap_smooth (ho hz)).differentiableAt (by simp))
    (P.injOn.mono ho)]
  apply setLIntegral_congr_fun hs
  intro z hz
  have he : density E x z = |(relative hd (fderiv ℝ P z)).det| * density E y (P z) :=
    density_transform hd _ (overlap_pullback (ho hz))
  dsimp only
  rw [he,ENNReal.ofReal_mul (abs_nonneg _)]

end Components
end
end PolarHeat.Riemann
