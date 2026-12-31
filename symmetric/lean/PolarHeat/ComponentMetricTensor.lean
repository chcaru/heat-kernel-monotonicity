/-
The pullback chart on an open component has literally the same metric coefficients throughout its target.
-/
import PolarHeat.ComponentCharts

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

open Pullback
variable {Y : Type} [TopologicalSpace Y] [T3Space Y] [PreconnectedSpace Y]
    {p : Y → X} (h : IsLocalHomeomorph p)
omit [FiniteDimensional ℝ E] in
theorem form_on_part (y : Y) (z : E) (hz : z ∈ (patch E h y).target) :
    letI := charts E h
    letI := tensor E h
    letI := distance E h
    chartForm y z = chartForm (p y) z := by
  letI := charts E h
  letI := manifold E h
  letI := tensor E h
  letI := smooth_tensor E h
  letI := distance E h
  have hi : (p ∘ (chartAt E y).symm) =ᶠ[𝓝 z] (chartAt E (p y)).symm := by
    filter_upwards [(patch E h y).open_target.mem_nhds hz] with w hw using backward E h y hw
  have he : ∀ f g : E → X, f =ᶠ[𝓝 z] g → ∀ u v : E,
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f z u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f z v⟫ =
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) g z u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) g z v⟫ := by
    intro f g hfg u v
    rw [hfg.mfderiv_eq,hfg.eq_of_nhds]
  ext u v
  have hu := he _ _ hi u v
  have ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E y).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((patch E h y).open_target.mem_nhds hz)
  rw [mfderiv_comp z ((smooth E h _).mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp))] at hu
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E y).symm z
  let e := (chartAt E y).symm z
  let G := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p e
  refine Eq.trans ?_ hu
  change ⟪D u,D v⟫ = ⟪G (D u),G (D v)⟫
  have hr (w : E) : (G (D w) : E) = (D w : E) := Pullback.differential E h e (D w)
  exact (congrArg₂ (fun a b : TangentSpace 𝓘(ℝ,E) (p e) => ⟪a,b⟫) (hr u) (hr v)).symm

end Components
end
end PolarHeat.Riemann
