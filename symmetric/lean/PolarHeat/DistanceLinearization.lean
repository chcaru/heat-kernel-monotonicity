/-
Uniform first-order distance expansion of a smooth map into a Riemannian manifold, including singular derivatives.
-/
import PolarHeat.NormSquareError
import PolarHeat.MixedDistance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → X} {p : F}

theorem distance_error (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:F), |dist (f (p+v)) (f p)^2 -
      ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f p v‖^2| ≤ ε*‖v‖^2 := by
  let C := chartAt E (f p)
  let a := C (f p)
  let D : E →L[ℝ] TangentSpace 𝓘(ℝ,E) (C.symm a) :=
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm a
  let q := fun y => (a,C (f y))
  have hp : f p ∈ C.source := mem_chart_source E _
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C (f p) :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hp)
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds (C.map_source hp))
  have hd := (hc.comp p hf).mdifferentiableAt (by simp)
  let d := fderiv ℝ (C ∘ f) p
  have hq : HasFDerivAt q ((0 : F →L[ℝ] E).prod d) p :=
    (hasFDerivAt_const a p).prodMk (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt
  obtain ⟨U,L,H⟩ := metric_normal (E := E) (f p)
  have hl := (H.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have ht := D.hasFDerivAt.comp p (hl.comp p hq).snd
  have ha : HasFDerivAt (fun y => D (L (q y)).2) (D.comp d) p := by
    have hm : (ContinuousLinearMap.snd ℝ E E).comp
        ((fderiv ℝ L (a,a)).comp ((0 : F →L[ℝ] E).prod d)) = d := by
      ext v
      exact H.vertical (d v)
    rw [← hm]
    exact ht
  have hb : ∀ v, ‖(D.comp d) v‖ = ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f p v‖ := by
    have hm : C.symm ∘ (C ∘ f) =ᶠ[𝓝 p] f := by
      filter_upwards [hf.continuousAt.eventually (C.open_source.mem_nhds hp)] with y hy
      exact C.left_inv hy
    have h := mfderiv_comp p (hi.mdifferentiableAt (by simp)) hd
    rw [hm.mfderiv_eq,mfderiv_eq_fderiv] at h
    intro v
    rw [h,← hm.eq_of_nhds]
    rfl
  have h0 : D (L (q p)).2 = 0 := by
    rw [show L (q p) = (a,0) from H.base]
    exact map_zero _
  have hnear : Tendsto (fun v : F => p + v) (𝓝 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (tendsto_id (x := (𝓝 (0 : F))))
  have hq' : Tendsto (fun v => q (p+v)) (𝓝 0) (𝓝 (a,a)) := hq.continuousAt.tendsto.comp hnear
  filter_upwards [norm_square_error ha h0 he,hq'.eventually (local_minimal H),
    hq'.eventually H.endpoints_eq,(hf.continuousAt.tendsto.comp hnear).eventually
      (C.open_source.mem_nhds hp)] with v hv heq hend hcv
  have h₁ : (L (q (p+v))).1 = a := congrArg Prod.fst hend
  let w := (L (q (p+v))).2
  change dist (C.symm (C (f p))) (C.symm (C (f (p+v)))) ^ 2 / 2 =
    chartForm (f p) (L (q (p+v))).1 w w / 2 at heq
  change f (p+v) ∈ C.source at hcv
  rw [h₁,C.left_inv hp,C.left_inv hcv,dist_comm] at heq
  have he₂ : dist (f (p+v)) (f p)^2 = ‖D w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp heq
  rw [he₂,← hb]
  exact hv

end
end PolarHeat.Riemann
