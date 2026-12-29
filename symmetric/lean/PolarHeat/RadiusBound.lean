/-
The action of a joining geodesic bounds the length from below for every curve in the same chart.
-/
import PolarHeat.SmoothRadius
import PolarHeat.ManifoldSpeed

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


variable {x : X} {A : E × E → ℝ} {γ : ℝ → X} {a : E}

omit [FiniteDimensional ℝ E]

lemma radius_le_length (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ)
    (hm : Set.MapsTo γ I (chartAt E x).source)
    (ht : ∀ t ∈ I, Geometry.Test (chartForm x) A (a,chartAt E x (γ t)))
    {ε : ℝ} (he : 0 < ε) :
    edist (radius A a ε (chartAt E x (γ 0))) (radius A a ε (chartAt E x (γ 1))) ≤
      pathELength 𝓘(ℝ,E) γ 0 1 := by
  let α := chartAt E x ∘ γ
  have hd (t : ℝ) (h : t ∈ I) : ContDiffAt ℝ 1 α t := by
    have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (chartAt E x) (γ t) :=
      contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (hm h))
    exact contMDiffAt_iff_contDiffAt.mp (hs.comp t (hc t))
  let β := radius A a ε ∘ α
  have hb : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) 1 β I := by
    rw [contMDiffOn_iff_contDiffOn]
    exact fun t h => (((ht t h).regular he).of_le (by simp) |>.comp t
      (hd t h)).contDiffWithinAt
  rw [IsRiemannianManifold.out («I» := 𝓘(ℝ,ℝ))]
  refine (riemannianEDist_le_pathELength hb rfl rfl zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
  have hI := Set.Ioo_subset_Icc_self ht'
  have hs := (ht t hI).derivative he (positive_chart ((chartAt E x).map_source (hm hI)))
    ((hd t hI).differentiableAt one_ne_zero) rfl
  rw [chart_speed ((hc t).mdifferentiableAt one_ne_zero) (hm hI)] at hs
  rw [← ofReal_norm,← ofReal_norm,norm_tangentSpace_vectorSpace,mfderiv_eq_fderiv]
  apply ENNReal.ofReal_le_ofReal
  change ‖deriv β t‖ ≤ _
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (norm_nonneg _)


lemma cost_le_length (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ)
    (hm : Set.MapsTo γ I (chartAt E x).source)
    (ht : ∀ t ∈ I, Geometry.Test (chartForm x) A (a,chartAt E x (γ t)))
    (hz : A (a,chartAt E x (γ 0)) = 0) :
    ENNReal.ofReal (Real.sqrt (2 * A (a,chartAt E x (γ 1)))) ≤
      pathELength 𝓘(ℝ,E) γ 0 1 := by
  let F := fun ε => edist (radius A a ε (chartAt E x (γ 0)))
    (radius A a ε (chartAt E x (γ 1)))
  have hd : Continuous F := by unfold F radius; fun_prop
  have hl : F 0 ≤ pathELength 𝓘(ℝ,E) γ 0 1 :=
    le_of_tendsto (hd.continuousAt.continuousWithinAt (s := Set.Ioi 0))
      (eventually_mem_nhdsWithin.mono fun _ h => radius_le_length hc hm ht h)
  simpa [F,radius,hz,edist_dist,Real.dist_eq,abs_of_nonneg] using hl

end
end PolarHeat.Riemann
