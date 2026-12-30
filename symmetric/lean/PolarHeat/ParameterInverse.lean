/-
Smooth recovery of test functions from regular Euclidean parameters.
-/
import PolarHeat.ParameterLaplacian
import PolarHeat.SmoothInverse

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

namespace Parameters

variable (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)

open Module
include s

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem regular_of_positive (hd : finrank ℝ T = finrank ℝ E)
    (hp : Positive (induced E φ a)) : Regular E φ a := by
  let A := fderiv ℝ (localMap E φ (φ a)) a
  have he := induced_local s (mem_chart_source E (φ a))
  have hi : Function.Injective A.toLinearMap := by
    intro u v huv
    by_contra hn
    have hpos := hp.pos _ (sub_ne_zero.mpr hn)
    rw [← he,map_sub] at hpos
    change A u = A v at huv
    change 0 < chartForm (φ a) _ (A u - A v) _ at hpos
    rw [huv,sub_self,map_zero] at hpos
    exact lt_irrefl _ hpos
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi hd).toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma Regular.local_inverse (hi : Regular E φ a) :
    ∃ ψ, LocalInverse (localMap E φ (φ a)) ψ a := by
  have hs : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ (localMap E φ (φ a)) y := by
    filter_upwards [(s a).continuousAt.eventually ((chartAt E _).open_source.mem_nhds
      (mem_chart_source E (φ a)))] with y hy using smooth s hy
  obtain ⟨A,hA⟩ := hi
  apply inverse_exists hs (A := A)
  rw [hA]
  exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt

omit [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma Regular.twice (hi : Regular E φ a) {f : X → ℝ} (hf : ContDiffAt ℝ 2 (f ∘ φ) a) :
    ContDiffAt ℝ 2 (inChart E f (φ a)) (chartAt E (φ a) (φ a)) := by
  obtain ⟨ψ,hψ⟩ := hi.local_inverse s
  have hd := hψ.regular.self_of_nhds
  have hl := hψ.left.self_of_nhds
  have he : inChart E f (φ a) =ᶠ[𝓝 (localMap E φ (φ a) a)] (f ∘ φ) ∘ ψ := by
    have hm : ∀ᶠ y in 𝓝 (localMap E φ (φ a) a), φ (ψ y) ∈ (chartAt E (φ a)).source :=
      (s.continuous.continuousAt.comp hd.continuousAt).eventually
        ((chartAt E (φ a)).open_source.mem_nhds (by
          simp only [Function.comp_apply,hl,mem_chart_source]))
    filter_upwards [hm,hψ.right] with y hy hr
    have hv := (chartAt E (φ a)).left_inv hy
    change chartAt E (φ a) (φ (ψ y)) = y at hr
    rw [hr] at hv
    exact congrArg f hv
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiffAt.comp _ _ (hd.of_le (by decide))
  rw [hl]
  exact hf
end Parameters
end
end PolarHeat.Riemann
