/-
The lifted group operations are smooth by the local lifting property of the Riemannian projection.
-/
import PolarHeat.GroupLiftStructure
import PolarHeat.SmoothCover
import PolarHeat.RotationLieGroup

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [ChartedSpace E Y] [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]

local notation "I" => 𝓘(ℝ,E)

lemma SmoothCover.lift_group [Group Y] [IsTopologicalGroup Y] [LieGroup I ∞ X]
    [IsManifold I ∞ Y] {F : Y →* X} (c : SmoothCover E F) : LieGroup I ∞ Y := by
  haveI : ContMDiffMul I ∞ Y := by
    constructor
    intro z
    letI : ChartedSpace (E × E) (Y × Y) := prodChartedSpace E Y E Y
    rw [← modelWithCornersSelf_prod]
    apply c.lift (D := E × E) (Z := Y × Y) (by exact continuous_mul.continuousAt)
    rw [modelWithCornersSelf_prod]
    have hm : ContMDiff ((I).prod I) I ∞ (fun z : Y × Y => F z.1 * F z.2) := (c.tangent.smooth.comp contMDiff_fst).mul
      (c.tangent.smooth.comp contMDiff_snd)
    simpa only [Function.comp_def,map_mul] using! hm z
  constructor
  intro y
  apply c.lift continuous_inv.continuousAt
  simpa only [Function.comp_def,map_inv] using c.tangent.smooth.inv y

end
end PolarHeat.Riemann
