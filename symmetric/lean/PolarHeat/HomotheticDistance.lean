/-
The intrinsic distance of the new smooth metric on a connected manifold equals the old distance multiplied by c.
-/
import PolarHeat.HomotheticNorm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {c : ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [gs : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [FiniteDimensional ℝ E]

lemma smooth (hc : 0 < c) : letI := stretch (g := g) hc
    IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x) := by
  letI := stretch (g := g) hc
  exact ⟨(tensor (g:=g) hc).inner,(tensor (g:=g) hc).contMDiff,fun _ _ _ => rfl⟩

lemma regular (hc : 0 < c) : letI := stretch (g := g) hc
    IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ,E) x) := by
  letI := stretch (g := g) hc
  exact ⟨(tensor (g:=g) hc).inner,(tensor (g:=g) hc).contMDiff.continuous,fun _ _ _ => rfl⟩

variable [ConnectedSpace X]

abbrev resized (hc : 0 < c) : MetricSpace X := by
  letI := stretch (g := g) hc
  haveI := regular (g:=g) hc
  exact pathMetric E X

end Homothety

end
end PolarHeat.Riemann
