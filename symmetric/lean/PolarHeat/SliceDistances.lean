/-
Every factor is isometric to its slice even without assuming symmetric or complete factors.
-/
import PolarHeat.InsertionIsometric
import PolarHeat.ImmersionBounds
import PolarHeat.SplitContraction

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

theorem Splits.slice (s : Symmetric E X) (x : X) (i : ι) (a b : Y i) :
    dist (insertAt e x i a) (insertAt e x i b) = dist a b := by
  refine le_antisymm (immersion_short (p.insert_smooth x i) (p.insert_speed x i) a b) ?_
  have h := p.contract s (insertAt e x i a) (insertAt e x i b)
  rw [insertAt_dist] at h
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp h

end ProductMetric

end
end PolarHeat.Riemann
