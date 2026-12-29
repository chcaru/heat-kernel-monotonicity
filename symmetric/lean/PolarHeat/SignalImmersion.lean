/-
The initial momentum formula makes the square-integrable profile map an immersion.
-/
import PolarHeat.HilbertSignals
import PolarHeat.SmoothSignals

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

namespace Signal

open Metric

variable [CompactSpace X]

variable {χ : ContDiffBump (0:ℝ)}
   (hχ : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞
      (fun p : X × X => fields χ p.1 p.2))
include hχ

lemma tangent (x : X) :
    Function.Injective (fderiv ℝ (fields χ ∘ (chartAt E x).symm) (chartAt E x x)) := by
  let C := chartAt E x
  let a := C x
  let F := fields χ ∘ C.symm
  have hx := mem_chart_source E x
  have hs : 0 < χ.rIn := χ.rIn_pos
  have hn : {y | dist x y ^ 2 / 2 < χ.rIn} ∈ 𝓝 x := by
    apply (isOpen_lt (((continuous_const.dist continuous_id).pow 2).div_const 2)
      continuous_const).mem_nhds
    simp [hs]
  intro u v he
  by_contra hn'
  obtain ⟨y,hy,ho,t,ht,hd⟩ := choose_obs x hn (u-v)
  have hl : obs x y a < χ.rIn := by
    change dist (C.symm (C x)) y ^ 2 / 2 < _
    rw [C.left_inv hx]
    exact hy
  have hu : (fun z => F z y) =ᶠ[𝓝 a] (fun z => 1 - obs x y z) := by
    filter_upwards [ho.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    exact near χ (div_nonneg (sq_nonneg _) two_pos.le) hz.le
  have hF := ((smooth_chart hχ x).contDiffAt (C.open_target.mem_nhds
    (C.map_source hx))).differentiableAt (by simp)
  have hL := (ContinuousMap.evalCLM ℝ y (M := ℝ)).hasFDerivAt.comp a hF.hasFDerivAt
  have hR := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) a).sub
    (ho.differentiableAt (by simp)).hasFDerivAt
  have hE := DFunLike.congr_fun (hL.unique (hR.congr_of_eventuallyEq hu)) (u-v)
  have h₁ : fderiv ℝ F a (u-v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
  change (ContinuousMap.evalCLM ℝ y (M := ℝ)) (fderiv ℝ F a (u-v)) =
    (0 - fderiv ℝ (obs x y) a) (u-v) at hE
  rw [h₁,map_zero,zero_sub,_root_.neg_apply,hd,neg_neg] at hE
  exact (mul_pos ht ((positive_chart (C.map_source hx)).pos _ (sub_ne_zero.mpr hn'))).ne' hE.symm

open Representation

theorem immersion [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : Immersion E (image μ χ) where
  smooth x := (contMDiffAt_iff_contDiffAt.mpr
    (ContinuousMap.toLp 2 μ ℝ (E := ℝ)).contDiff.contDiffAt).comp x (smooth hχ x)
  separates := (ContinuousMap.toLp_injective μ).comp (injective χ)
  injective x := by
    have h := mem_chart_source E x
    let C := chartAt E x
    let L : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
    have hd := ((smooth_chart hχ x).contDiffAt (C.open_target.mem_nhds
      (C.map_source h))).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (L ∘ (fields χ ∘ C.symm)) (C x))
    rw [fderiv_comp (C x) (L.differentiableAt) hd,L.fderiv]
    exact (ContinuousMap.toLp_injective μ (p := 2) (𝕜 := ℝ) (E := ℝ)).comp (tangent hχ x)

end Signal

end
end PolarHeat.Riemann
