/-
Recover a smooth inverse for a tangent isometry in coordinates without prior inverse regularity.
-/
import PolarHeat.SmoothCover
import PolarHeat.SmoothInverse

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace CoverCriterion

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {p : Y → X} (a : TangentIsometry E p)
include a

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y] in
theorem inverse (y : Y) :
    let f := chartAt E (p y) ∘ p ∘ (chartAt E y).symm
    ∃ g : E → E, ContDiffAt ℝ ∞ g (chartAt E (p y) (p y)) ∧
      ∀ᶠ z in 𝓝 (chartAt E y y), g (f z) = z := by
  intro f
  let b := chartAt E y y
  have hc : ContDiffAt ℝ ∞ f b := by
    have h := (contMDiffAt_iff.mp (a.smooth y)).2
    rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at h
    exact h
  let A := fderiv ℝ f b
  have hA : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y) = A := by
    rw [mfderiv,if_pos ((a.smooth y).mdifferentiableAt (by simp)),
      modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    rfl
  have hi : Function.Injective A.toLinearMap := by
    intro u v he
    have h : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y u = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v := by
      exact (DFunLike.congr_fun hA u).trans (he.trans (DFunLike.congr_fun hA v).symm)
    have hi : Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y) := by
      intro z w hzw
      have hn := a.speed y (z-w)
      rw [map_sub,hzw,sub_self,norm_zero] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
    exact hi h
  let B := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt f (B : E →L[ℝ] E) b := (hc.differentiableAt (by simp)).hasFDerivAt
  let k := hc.toOpenPartialHomeomorph f hd (by simp)
  have hu : b ∈ k.source := hc.mem_toOpenPartialHomeomorph_source hd _
  have he : f b = chartAt E (p y) (p y) := by
    simp only [f,b,Function.comp_apply,(chartAt E y).left_inv (mem_chart_source E y)]
  have hk : k.symm (f b) = b := k.left_inv hu
  have hs : ContDiffAt ℝ ∞ k.symm (f b) :=
    k.contDiffAt_symm (k.map_source hu) (f₀':=B) (by rw [hk]; exact hd)
      (by rw [hk]; exact hc)
  refine ⟨k.symm,by rwa [← he],?_⟩
  filter_upwards [k.open_source.mem_nhds hu] with z hz using k.left_inv hz

end CoverCriterion

end
end PolarHeat.Riemann
