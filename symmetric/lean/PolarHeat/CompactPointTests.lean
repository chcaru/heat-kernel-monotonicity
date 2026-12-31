/-
Time rigidity and both cut estimates for any classical point-source family. Distinct minimizing curves are counted on the traversed interval.
-/
import PolarHeat.CompactPointHeat
import PolarHeat.CompactLogGradient
import PolarHeat.InfiniteMinimizers
import PolarHeat.LeastLengthEquation

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Y => TangentSpace 𝓘(ℝ,E) x)]

variable [FiniteDimensional ℝ E]

open Levi PDE

theorem compact_tests :
    letI := intrinsic E Y
    letI := borel Y
    ∀ {C : Connection E Y} {μ : Measure Y} {K : ℝ → Y → Y → ℝ},
    IsLevi C → ProbabilityVolume E μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    (∀ {J : Type} [Fintype J] (c : J → ℝ) (p q : J → TestJet E Y),
    let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
      ∀ t, 0 < t → f t = 0) ∧
    ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t)) ∧
    (∀ (a : Y) (c : ℝ → Y) (B : ℝ)
    (_ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0)
    (_ : HasDerivAt (fun u => dist a (c u)^2/2) B 0),
    Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t a (c u))) 0)
      (𝓝[>] 0) (𝓝 (-B))) ∧
    (∀ (a y : Y)
    (_ : {f : Set.Icc (0:ℝ) 1 → Y | ∃ γ : ℝ → Y,
      Segment γ ∧ γ 0 = a ∧ γ 1 = y ∧ f = fun t : Set.Icc (0:ℝ) 1 => γ t}.Infinite),
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ E:ℝ)/2) *
      Real.exp (dist a y^2/(4*t)) * K t a y) (𝓝[>] 0) atTop) ∧
    (∀ (a y : Y)
    (_ : {f : Set.Icc (0:ℝ) 1 → Y | ∃ γ : ℝ → Y,
      Affine.Minimizing E γ ∧ γ 0 = a ∧ γ 1 = y ∧ f = fun t : Set.Icc (0:ℝ) 1 => γ t}.Infinite),
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ E:ℝ)/2) *
      Real.exp (dist a y^2/(4*t)) * K t a y) (𝓝[>] 0) atTop) := by
  letI := intrinsic E Y
  letI := agrees (E:=E) (X:=Y)
  letI := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  intro C μ K h v u
  have k := (compact_point h (K:=K) v).mp u
  refine ⟨fun c p q => k.compact_rigidity c p q,
    fun a c B hc hb => k.logarithmic_limit hc hb,
    fun a y hm => k.many_geodesics a y hm,?_⟩
  intro a y hm
  apply k.many_geodesics a y
  apply hm.mono
  rintro f ⟨γ,hγ,h₀,h₁,hf⟩
  exact ⟨γ,(Affine.shortest.mp (Affine.least_length.mp hγ)).2,h₀,h₁,hf⟩

end TensorIsometry

end
end PolarHeat.Riemann
