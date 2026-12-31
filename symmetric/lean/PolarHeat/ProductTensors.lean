/-
Polarizing the speed identity gives the direct sum of the metric tensors.
-/
import PolarHeat.ProductLengths

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (P : MetricProduct X Y)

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

theorem tensors (x : X) (v w : TangentSpace 𝓘(ℝ,E) x) :
    ⟪v,w⟫ = ∑ i, ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => P.e y i) x v,
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => P.e y i) x w⟫ := by
  have h := norms (E:=E) (F:=F) P x (v+w)
  simp only [map_add,norm_add_sq_real,sum_add_distrib,← mul_sum] at h
  linarith [norms (E:=E) (F:=F) P x v,norms (E:=E) (F:=F) P x w]

end ProductMetric

end
end PolarHeat.Riemann
