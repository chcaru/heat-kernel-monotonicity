/-
Join two points of a factor by projecting a geodesic with the right speed bound.
-/
import PolarHeat.SliceDistances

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

theorem Splits.paths (s : Symmetric E X) (x : X) (i : ι) (a b : Y i) :
    ∃ c : ℝ → Y i, c 0 = a ∧ c 1 = b ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,F i) ∞ c ∧
      ∀ t, ∃ w : ℝ, 0 ≤ w ∧ w ≤ dist a b^2 ∧
        Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2) (𝓝[≠] 0) (𝓝 w) := by
  obtain ⟨c,h₀,h₁,hc,hg⟩ := line s (insertAt e x i a) (insertAt e x i b)
  rw [p.slice s] at hg
  let f (t : ℝ) := e (c t) i
  have hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,F i) ∞ f := ((components.mp p.forward) i).comp hc
  refine ⟨f,by simp [f,h₀,insertAt_apply],
    by simp [f,h₁,insertAt_apply],hf,fun t => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,F i) (fun u => f (t+u)) 0 :=
    ((hf.comp (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id))) _).mdifferentiableAt
      (by simp)
  have h := intrinsic_speed hd
  simp only [add_zero] at h
  refine ⟨_,sq_nonneg _,?_,h⟩
  apply le_of_tendsto_of_tendsto h ((p.velocity hc t _).mp (hg.ratio t))
  exact Eventually.of_forall fun u => div_le_div_of_nonneg_right
    (single_le_sum (fun j _ => sq_nonneg (dist (e (c t) j) (e (c (t+u)) j))) (mem_univ i))
    (sq_nonneg _)

end ProductMetric

end
end PolarHeat.Riemann
