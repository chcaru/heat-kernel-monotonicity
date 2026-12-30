/-
Finite sums and restriction to a neighborhood commute with the pointwise Laplacian.
-/
import PolarHeat.LaplaceGerm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

namespace Fibre
variable {x : X} {f g : X → ℝ} {a b : ℝ}

theorem Jet.sum {ι : Type} {u : ι → X → ℝ} {v : ι → ℝ} (s : Finset ι)
    (h : ∀ i, Jet E x (u i) (v i)) :
    Jet E x (fun y => ∑ i ∈ s, u i y) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const,laplacian_const _ _⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Jet.germ (hf : Jet E x f a) (he : g =ᶠ[𝓝 x] f) : Jet E x g a := by
  have ht := ((chartAt E x).symm.continuousAt
    ((chartAt E x).map_source (mem_chart_source E x))).tendsto
  rw [(chartAt E x).left_inv (mem_chart_source E _)] at ht
  have hc : inChart E g x =ᶠ[𝓝 (chartAt E x x)] inChart E f x := ht.eventually he
  refine ⟨hf.1.congr_of_eventuallyEq hc,?_⟩
  rw [← hf.2]
  simp only [laplacian,second,hc.fderiv_eq,(hc.fderiv (𝕜 := ℝ)).fderiv_eq]

end Fibre
end
end PolarHeat.Riemann
