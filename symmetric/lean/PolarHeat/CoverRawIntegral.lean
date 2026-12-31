/-
The integral upstairs equals the integral of the unweighted fibre sum against raw Riemannian volume.
-/
import PolarHeat.VolumeOnCover
import PolarHeat.IntegralGluing
import PolarHeat.VolumeNormalization

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

open Sheets
open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Measure X} {β : Measure Y}

variable [CompactSpace X] [CompactSpace Y]

include c

theorem raw_integral (a : Raw E α) (d : Raw F β) {g : X → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂α) = ∫ z, Sheets.total c.2.1 g z ∂β := by
  classical
  haveI := a.locally_finite
  haveI := d.locally_finite
  choose U ho hu hi using c.local_volume a d
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun z _ => mem_iUnion.mpr ⟨z,hu z⟩)
  have hx := hg.integrable_of_hasCompactSupport (μ:=α) (.of_compactSpace _)
  have hy := (Sheets.continuous c.2.1 c.1 hg).integrable_of_hasCompactSupport
    (μ:=β) (.of_compactSpace _)
  exact Sheets.combine c.2.1.continuous.measurable hx hy (fun i => (ho i).measurableSet) f hf
    (fun i s hm hs => hi i s hm hs g hx)

end RiemannianCover
end
end PolarHeat.Riemann
