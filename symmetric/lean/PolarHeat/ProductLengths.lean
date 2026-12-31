/-
The tangent norm splits on an intrinsic distance product.
-/
import PolarHeat.ComponentSpeeds
import PolarHeat.ProductDiffeomorphism
import PolarHeat.TangentArc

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

theorem norms (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    ‖v‖^2 = ∑ i, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => P.e y i) x v‖^2 := by
  obtain ⟨c,h⟩ := arc_exists (E:=E) x v
  have hx := h.start
  subst x
  have hv := h.slope
  subst v
  have hd := intrinsic_speed h.diff
  simp only [P.pythagoras] at hd
  exact tendsto_nhds_unique hd (speeds P.e (project (E:=E) (F:=F) P) h.diff)

end ProductMetric

end
end PolarHeat.Riemann
