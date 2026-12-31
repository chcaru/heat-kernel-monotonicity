/-
Following the minimizing geodesics of the factors simultaneously gives the reverse inequality.
-/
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

theorem Splits.expand (u : ∀ i, Symmetric (F i) (Y i)) (x y : X) :
    dist x y ^ 2 ≤ ∑ i, dist (e x i) (e y i)^2 := by
  choose f hx hy hf hg using fun i => line (u i) (e x i) (e y i)
  let g := fun t i => f i t
  let c := e.symm ∘ g
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c :=
    p.backward.comp ((components (f:=g)).mpr hf)
  have he (t : ℝ) : e (c t) = g t := e.apply_symm_apply _
  have h₀ : c 0 = x := e.injective ((he 0).trans (funext hx))
  have h₁ : c 1 = y := e.injective ((he 1).trans (funext hy))
  have h := bound hc.continuous (sum_nonneg (s:=univ)
    (fun i _ => sq_nonneg (dist (e x i) (e y i)))) (fun t => by
      apply (p.velocity hc t _).mpr
      simp only [he,Finset.sum_div]
      exact tendsto_finsetSum _ (fun i _ => (hg i).ratio t))
  rwa [h₀,h₁] at h

end ProductMetric

end
end PolarHeat.Riemann
