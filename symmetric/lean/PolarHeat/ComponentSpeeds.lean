/-
The simultaneous first variations of squared component distances recover the sum of squared differential norms.
-/
import PolarHeat.IntrinsicSpeed
import PolarHeat.ProductSmoothMaps

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (e : X ≃ (∀ i, Y i))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i) (fun y : Y i =>
      TangentSpace 𝓘(ℝ,F i) y)]

theorem speeds (h : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F i) ∞ (fun x => e x i))
    {c : ℝ → X} (hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0) :
    Tendsto (fun t => (∑ i, dist (e (c 0) i) (e (c t) i) ^ 2) / t^2) (𝓝[≠] 0)
      (𝓝 (∑ i, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun x => e x i) (c 0)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 1)‖^2)) := by
  simp only [Finset.sum_div]
  apply tendsto_finsetSum
  intro i _
  have hp := (h i (c 0)).mdifferentiableAt (by simp)
  have ht := intrinsic_speed (hp.comp 0 hd)
  rw [mfderiv_comp 0 hp hd] at ht
  exact ht

end ProductMetric

end
end PolarHeat.Riemann
