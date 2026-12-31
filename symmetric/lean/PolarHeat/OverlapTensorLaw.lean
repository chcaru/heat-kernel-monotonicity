/-
Chart changes preserve the metric tensor without requiring the extended Riemannian distance to be finite between components.
-/
import PolarHeat.FieldTransition
import PolarHeat.ChartJacobian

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

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem overlap_smooth (hz : z ∈ (Levi.overlap E x y).source) :
    ContDiffAt ℝ ∞ (Levi.overlap E x y) z := by
  obtain ⟨ha,hb⟩ := in_overlap.mp hz
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffOn_chart.contMDiffAt ((chartAt E y).open_source.mem_nhds hb)).comp z
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds ha))

omit [FiniteDimensional ℝ E] in
theorem overlap_pullback (hz : z ∈ (Levi.overlap E x y).source) (u v : E) :
    chartForm y (Levi.overlap E x y z)
      (fderiv ℝ (Levi.overlap E x y) z u) (fderiv ℝ (Levi.overlap E x y) z v) =
      chartForm x z u v := by
  let P := Levi.overlap E x y
  obtain ⟨h1,h2⟩ := in_overlap.mp hz
  have h3 : P z ∈ (chartAt E y).target := (chartAt E y).map_source h2
  have hY : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E y).symm (P z) :=
    (contMDiffOn_chart_symm (n := ∞) |>.contMDiffAt ((chartAt E y).open_target.mem_nhds h3)).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) P z :=
    mdifferentiableAt_iff_differentiableAt.mpr ((overlap_smooth hz).differentiableAt (by simp))
  have he : (chartAt E y).symm ∘ P =ᶠ[𝓝 z] (chartAt E x).symm := by
    filter_upwards [P.open_source.mem_nhds hz] with w hw using image_eq hw
  have eq : ∀ f g : E → X, f =ᶠ[𝓝 z] g →
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f z u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f z v⟫ =
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) g z u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) g z v⟫ := by
    intro f g h
    rw [h.mfderiv_eq,h.eq_of_nhds]
  have hi := eq _ _ he
  rw [mfderiv_comp z hY hP,mfderiv_eq_fderiv] at hi
  exact hi

end Components
end
end PolarHeat.Riemann
