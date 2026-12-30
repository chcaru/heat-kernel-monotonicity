/-
Local differentiable extension of spatial slices to the ambient representation.
-/
import PolarHeat.PullTwice
import PolarHeat.RealizedAction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

open Representation

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem Twice.extend {b : X → T} {f : X → ℝ} (hf : Twice E f)
    (h : Full E b) (x : X) :
    ∃ A : T → ℝ, DifferentiableAt ℝ A (b x) ∧ ∀ᶠ y in 𝓝 x, f y = A (b y) := by
  obtain ⟨g,hg,he⟩ := h.inverse x
  have hx := mem_chart_source E x
  have hm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) (g (b x)) := by
    rw [he.self_of_nhds]
    exact contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
  have ht := contMDiffAt_iff_contDiffAt.mp (hm.comp _ hg)
  refine ⟨inChart E f x ∘ (chartAt E x ∘ g),?_,?_⟩
  · apply DifferentiableAt.comp _ _ (ht.differentiableAt (by simp))
    rw [Function.comp_apply,he.self_of_nhds]
    exact (hf x).differentiableAt (by decide)
  filter_upwards [he,(chartAt E x).open_source.mem_nhds hx] with y hy hy'
  simp only [Function.comp_apply,hy,inChart,(chartAt E x).left_inv hy']
end
end PolarHeat.Riemann
