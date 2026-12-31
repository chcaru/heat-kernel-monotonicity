/-
A constant-speed minimizing geodesic bounds the product distance by the original one.
-/
import PolarHeat.SplitVelocity
import PolarHeat.UniformMetricSpeed
import PolarHeat.EuclideanProduct
import PolarHeat.JoiningLines

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    {e : X ≃ (∀ i, Y i)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i) (fun y : Y i =>
      TangentSpace 𝓘(ℝ,F i) y)]

variable (p : Splits (E:=E) (F:=F) e)
include p

theorem Splits.contract (s : Symmetric E X) (x y : X) :
    (∑ i, dist (e x i) (e y i)^2) ≤ dist x y ^ 2 := by
  obtain ⟨c,rfl,rfl,hc,hg⟩ := line s x y
  let g := fun t => (PiLp.homeomorph 2 Y).symm (e (c t))
  have h : Continuous g :=
    (PiLp.homeomorph 2 Y).symm.continuous.comp (p.forward.continuous.comp hc.continuous)
  have he := bound h (sq_nonneg (dist (c 0) (c 1))) (fun t => by
    simp only [MetricProduct.square]
    exact (p.velocity hc t _).mp (hg.ratio t))
  rw [MetricProduct.square] at he
  exact he

end ProductMetric

end
end PolarHeat.Riemann
