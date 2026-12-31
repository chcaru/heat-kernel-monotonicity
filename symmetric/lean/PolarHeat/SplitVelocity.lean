/-
The squared speed of an arbitrary smooth path is unchanged on passing to the Euclidean product.
-/
import PolarHeat.TensorSplitting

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

theorem Splits.velocity {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c) (t w : ℝ) :
    Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2) (𝓝[≠] 0) (𝓝 w) ↔
    Tendsto (fun u => (∑ i, dist (e (c t) i) (e (c (t+u)) i)^2) / u^2) (𝓝[≠] 0) (𝓝 w) := by
  let g (u : ℝ) := c (t+u)
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g 0 :=
    ((hc.comp (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id))) _).mdifferentiableAt
      (by simp)
  have h := intrinsic_speed hd
  have h' := speeds e (components.mp p.forward) hd
  have hi := p.tensor (g 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g 0 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g 0 1)
  simp only [real_inner_self_eq_norm_sq] at hi
  rw [← hi] at h'
  simp only [g,add_zero] at h h'
  exact ⟨fun hw => (tendsto_nhds_unique h hw) ▸ h',
    fun hw => (tendsto_nhds_unique h' hw) ▸ h⟩

end ProductMetric

end
end PolarHeat.Riemann
