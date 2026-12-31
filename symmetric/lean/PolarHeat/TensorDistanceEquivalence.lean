/-
For compact symmetric factors the ordinary Riemannian product is equivalent to the squared distance test.
-/
import PolarHeat.SplitExpansion

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (e : X ≃ (∀ i, Y i))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]

theorem criterion (s : Symmetric E X) (u : ∀ i, Symmetric (F i) (Y i)) :
    Splits (E:=E) (F:=F) e ↔ ∀ x y : X, dist x y^2 = ∑ i, dist (e x i) (e y i)^2 := by
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  letI : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i) := fun i => (u i).manifold
  letI : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i) := fun i => (u i).distance
  letI : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i) (fun y : Y i =>
      TangentSpace 𝓘(ℝ,F i) y) := fun i => (u i).tensor
  constructor
  · exact fun h x y => le_antisymm (h.expand u x y) (h.contract s x y)
  intro h
  let P : MetricProduct X Y := ⟨e,h⟩
  let d := diffeo (E:=E) (F:=F) P
  exact ⟨d.contMDiff_toFun,d.contMDiff_invFun,tensors P⟩

end ProductMetric

end
end PolarHeat.Riemann
