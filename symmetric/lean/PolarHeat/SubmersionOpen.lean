/-
A smooth map from a normed space with surjective derivative covers a neighborhood in a Riemannian manifold.
-/
import PolarHeat.RiemannNormal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem open_of_surjective {f : F → X} {a : F}
    (hs : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f a)
    (hd : Function.Surjective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f a)) :
    Filter.map f (𝓝 a) = 𝓝 (f a) := by
  let C := chartAt E (f a)
  have hx : f a ∈ C.source := mem_chart_source E _
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C (f a) :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hx)
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm (C (f a)) :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds (C.map_source hx))
  have hcs : Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C (f a)) := by
    have he : C ∘ C.symm =ᶠ[𝓝 (C (f a))] id := by
      filter_upwards [C.open_target.mem_nhds (C.map_source hx)] with z hz using C.right_inv hz
    have hh : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) C (C.symm (C (f a))) := by
      rw [C.left_inv hx]
      exact hc.mdifferentiableAt (by simp)
    have hw := mfderiv_comp _ hh (hi.mdifferentiableAt (by simp))
    rw [he.mfderiv_eq,mfderiv_id,C.left_inv hx] at hw
    exact fun v => ⟨_,(DFunLike.congr_fun hw v).symm⟩
  have hh := mfderiv_comp _ (hc.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hh
  have hg := (contMDiffAt_iff_contDiffAt.mp (hc.comp a hs)).hasStrictFDerivAt (by simp)
  have hp : LinearMap.range (fderiv ℝ (C ∘ f) a).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨u,hu⟩ := hcs v
    obtain ⟨w,hw⟩ := hd u
    exact ⟨w,(DFunLike.congr_fun hh w).trans ((congrArg _ hw).trans hu)⟩
  have he : f =ᶠ[𝓝 a] C.symm ∘ (C ∘ f) := by
    filter_upwards [hs.continuousAt.eventually (C.open_source.mem_nhds hx)] with z hz
    exact (C.left_inv hz).symm
  rw [map_congr he,← Filter.map_map,hg.map_nhds_eq_of_surj hp,
    Function.comp_apply,C.symm.map_nhds_eq (C.map_source hx),C.left_inv hx]

end
end PolarHeat.Riemann
