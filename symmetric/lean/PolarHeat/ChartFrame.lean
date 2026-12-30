/-
Local orthonormal coordinates for the metric tensor in any manifold chart.
-/
import PolarHeat.MovingFrame
import PolarHeat.RiemannNormal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem chart_frame (x : X) :
    ∃ A : E → E →L[ℝ] E, ∀ᶠ y in 𝓝 (chartAt E x x), ContDiffAt ℝ ∞ A y ∧
      ∀ v w, chartForm x y (A y v) (A y w) = ⟪v,w⟫ := by
  let a := chartAt E x x
  have ha : a ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  let T := TangentSpace 𝓘(ℝ,E) ((chartAt E x).symm a)
  let D : E →L[ℝ] T := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm a
  haveI : FiniteDimensional ℝ T := (inferInstance : FiniteDimensional ℝ E)
  let e := LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap (lift_inj ha) rfl
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ T := stdOrthonormalBasis ℝ T
  refine MovingFrame.frame (b := fun i => e.symm (b i)) (stdOrthonormalBasis ℝ E) ?_ ?_
  · intro i j
    change ⟪e (e.symm (b i)),e (e.symm (b j))⟫ = _
    rw [e.apply_symm_apply,e.apply_symm_apply,b.inner_eq_ite]
  filter_upwards [(chartAt E x).open_target.mem_nhds ha] with y hy
  exact ⟨(chartForm_smooth x).contDiffAt ((chartAt E x).open_target.mem_nhds hy),positive_chart hy⟩
end
end PolarHeat.Riemann
