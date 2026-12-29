/-
Volume integrals agree on a chart overlap across a bijective distance isometry.
-/
import PolarHeat.JacobianModels
import PolarHeat.IsometryPullback

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]


namespace Change

variable {y : Y} {e : X ≃ᵢ Y} {z : E}


open Module

lemma rank_eq (e : X ≃ᵢ Y) (x : X) : finrank ℝ E = finrank ℝ F := by
  have hi := bijective (center_in (E := E) (F := F) e x)
  exact (LinearEquiv.ofBijective _ hi).finrank_eq

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem jacobian {s : Set E} (hs : MeasurableSet s)
    (ho : s ⊆ (transition E F e x y).source) :
    ∫⁻ w in transition E F e x y '' s, ENNReal.ofReal (density F y w) =
      ∫⁻ z in s, ENNReal.ofReal (density E x z) := by
  let P := transition E F e x y
  have hd := rank_eq (E := E) (F := F) e x
  rw [change_of_variables hd hs (fun z hz => (regular (ho hz)).differentiableAt (by simp))
    (P.injOn.mono ho)]
  apply setLIntegral_congr_fun hs
  intro z hz
  have he : density E x z = |(relative hd (fderiv ℝ P z)).det| * density F y (P z) :=
    density_transform hd _ (pullback (ho hz))
  dsimp only
  rw [he,ENNReal.ofReal_mul (abs_nonneg _)]

end Change

end
end PolarHeat.Riemann
