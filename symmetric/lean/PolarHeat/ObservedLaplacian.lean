/-
A continuous family of Laplacians represents every bounded linear observation of a smooth family.
-/
import PolarHeat.LinearTestHessian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem spatial {W : X → V} (hW : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ W) (x : X) :
    ∃ v : V, ∀ L : StrongDual ℝ V, laplacian E (L ∘ W) x = L v := by
  let z := chartAt E x x
  let U := W ∘ (chartAt E x).symm
  let w := frame E x
  have hy := (chartAt E x).map_source (mem_chart_source E x)
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hy)
  have hu : ContDiffAt ℝ 2 U z :=
    (contMDiffAt_iff_contDiffAt.mp ((hW _).comp _ h)).of_le (by decide)
  refine ⟨∑ i, (fderiv ℝ (fderiv ℝ U) z (w i) (w i) -
    ∑ j, connection E x (w i) (w j) • fderiv ℝ U z (w j)),fun L => ?_⟩
  unfold laplacian
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change second (L ∘ U) z (w i) (w i) -
    ∑ j, connection E x (w i) (w j) * fderiv ℝ (L ∘ U) z (w j) = _
  rw [second_read hu,fderiv_comp _ L.differentiableAt (hu.differentiableAt (by decide)),
    L.fderiv,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply]

end
end PolarHeat.Riemann.Diffusion
