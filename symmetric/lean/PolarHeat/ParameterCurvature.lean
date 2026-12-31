/-
Levi-Civita curvature in a parametrization transforms to the curvature in the manifold chart.
-/
import PolarHeat.RegularWindow
import PolarHeat.CurvatureChange

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

namespace Parameters

variable (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)

include s

theorem Regular.pull_near (hi : Regular E φ a) :
    ∀ᶠ y in 𝓝 a, Positive (induced E φ y) ∧
      Pull (induced E φ) (chartForm (φ a)) (localMap E φ (φ a)) y := by
  obtain ⟨ψ,hψ⟩ := hi.local_inverse s
  have hp := hi.positive_near s
  obtain ⟨A,hA⟩ := hi
  have hd := hψ.smooth.self_of_nhds.differentiableAt (by simp)
  have hh : HasFDerivAt (localMap E φ (φ a)) (A : T →L[ℝ] E) a := hA.symm ▸ hd.hasFDerivAt
  let C := chartAt E (φ a)
  filter_upwards [nearby_invertible hψ.smooth hh,hp,
    (s a).continuousAt.eventually (C.open_source.mem_nhds (mem_chart_source _ _))] with y hy hp' hz
  obtain ⟨B,hB⟩ := hy
  have hn := C.open_target.mem_nhds (C.map_source hz)
  refine ⟨hp',((induced_smooth s).differentiable (by simp) y),
    ((chartForm_smooth _).contDiffAt hn).differentiableAt (by simp),
    (smooth s hz).of_le (by decide),?_,positive_chart (C.map_source hz),?_⟩
  · rw [hB.fderiv]
    exact B.surjective
  filter_upwards [(s y).continuousAt.eventually (C.open_source.mem_nhds hz)] with z hz'
  exact induced_local s hz'

end Parameters
end
end PolarHeat.Riemann
