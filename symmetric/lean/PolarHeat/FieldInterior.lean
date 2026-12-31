/-
Differentiability of the coordinate field throughout the chart.
-/
import PolarHeat.RecoverChartedField
import PolarHeat.ChartedFieldDifferentiable

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

theorem diff_at (ht : z ∈ (chartAt E p).target) (hy : FieldAt Y ((chartAt E p).symm z)) :
    DifferentiableAt ℝ (coord p Y) z := by
  let C := chartAt E p
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds ht)
  have hd := MDifferentiableAt.mpullback_vectorField (V:=Y) hy hs (invertible ht) (by decide)
  have hc := (contMDiff_tangentBundleModelSpaceHomeomorph (I:=𝓘(ℝ,E))
    (n:=∞)).mdifferentiable (by simp)
  have hh := (hc _).comp z hd
  rw [mdifferentiableAt_iff,modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ] at hh
  exact hh.2.snd

end Levi
end
end PolarHeat.Riemann
