/-
Recover a smooth map from its continuous values and the smoothness of centered observations.
-/
import PolarHeat.DistanceDifferences

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

theorem detect_centered {x : X} {f : X → Y} (hc : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 (f x), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞
      (fun z => dist (f z) y ^ 2 / 2 - dist (f z) (f x)^2 / 2) x) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  let b := chartAt F (f x)
  have h₁ : f x ∈ b.source := mem_chart_source F (f x)
  obtain ⟨y,L,hy,hL,hI⟩ := differences (E := F) (f x) h
  let Q := fun z : X => fun i => dist (f z) (y i)^2 / 2 - dist (f z) (f x)^2 / 2
  have hq : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,_) ∞ Q x := contMDiffAt_pi_space.mpr hy
  have hq0 : Q x = fun i =>
      obs (f x) (y i) (b (f x)) - obs (f x) (f x) (b (f x)) := by
    ext i
    simp only [Q,obs,b,(chartAt F (f x)).left_inv h₁]
  rw [← hq0] at hL
  have hl : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (L ∘ Q) x :=
    (contMDiffAt_iff_contDiffAt.mpr hL).comp x hq
  have ht := (b.continuousAt h₁).tendsto.comp hc.tendsto
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (b ∘ f) x := by
    apply hl.congr_of_eventuallyEq
    filter_upwards [ht.eventually hI,hc.eventually (b.open_source.mem_nhds h₁)] with z hz hm
    refine Eq.trans hz.symm (congrArg L ?_)
    ext i
    change dist (b.symm (b (f z))) (y i)^2 / 2 - dist (b.symm (b (f z))) (f x)^2 / 2 =
       dist (f z) (y i)^2 / 2 - dist (f z) (f x)^2 / 2
    rw [b.left_inv hm]
  have hi : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ b.symm (b (f x)) :=
    contMDiffOn_chart_symm.contMDiffAt (b.open_target.mem_nhds (b.map_source h₁))
  exact (hi.comp x hs).congr_of_eventuallyEq ((hc.eventually (b.open_source.mem_nhds h₁)).mono
    fun z hz => (b.left_inv hz).symm)
end ProductMetric

end
end PolarHeat.Riemann
