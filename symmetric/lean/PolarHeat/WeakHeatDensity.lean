/-
The positive weak trajectory has a unique canonical density formula at every positive time.
-/
import PolarHeat.GaussianLimitPairing

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

def field (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : ℝ → StrongDual ℝ C(X,ℝ)) (t : ℝ) (x : X) :=
  (reading E (functional μ 1) x)⁻¹ * reading E (A t) x

include ev v

theorem Evolution.density (hl : Positive l) (ht : 0 < t) (g : C(X,ℝ)) :
    A t g = ∫ y, field E μ A t y * g y ∂μ := by
  let h : C(X,ℝ) := ⟨fun x => g x * (massMap v x)⁻¹,
    g.continuous.mul ((massMap v).continuous.inv₀ (fun x => (mass_pos v x).ne'))⟩
  have he : h * massMap v = g := by
    ext x
    exact inv_mul_cancel_right₀ (mass_pos v x).ne' (g x)
  have h₁ := ev.pairing v hl ht h
  rw [he] at h₁
  refine h₁.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change g x * (reading E (functional μ 1) x)⁻¹ * _ =
    (reading E (functional μ 1) x)⁻¹ * _ * g x
  ring

theorem Evolution.density_family (hl : Positive l) {I : Type} [TopologicalSpace I]
    [CompactSpace I] [Nonempty I] {τ : C(I,ℝ)} (hτ : ∀ i, 0 < τ i) :
    ∃ W : X → C(I,ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,C(I,ℝ)) ∞ W ∧
      ∀ x i, W x i = field E μ A (τ i) x := by
  obtain ⟨W,hW,e⟩ := ev.family hl hτ
  have hg := (volume_smooth v).inv₀ fun x => (mass_pos v x).ne'
  exact ⟨_,hg.smul hW,fun x i => congrArg ((reading E (functional μ 1) x)⁻¹ * ·) (e x i)⟩

end
end PolarHeat.Riemann.Diffusion
