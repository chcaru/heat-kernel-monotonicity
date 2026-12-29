/-
The geodesic joining nearby coordinate points gives the upper bound on intrinsic distance.
-/
import PolarHeat.ManifoldSpeed
import PolarHeat.SprayLine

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


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma length_constant {γ : ℝ → X} {B : ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖^2 = B) :
    pathELength 𝓘(ℝ,E) γ 0 1 = ENNReal.ofReal (Real.sqrt B) := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have he : ∀ᵐ t ∂volume.restrict (Set.Ioo (0:ℝ) 1),
      ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖ₑ = ENNReal.ofReal (Real.sqrt B) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← h t ht,Real.sqrt_sq (norm_nonneg _),ofReal_norm]
  rw [lintegral_congr_ae he,setLIntegral_const,Real.volume_Ioo]
  simp

variable {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

lemma trajectory_length (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ p in 𝓝 (chartAt E x x,chartAt E x x),
      pathELength 𝓘(ℝ,E) ((chartAt E x).symm ∘ line U (L p)) 0 1 =
        ENNReal.ofReal (Real.sqrt (2 * Geometry.cost (chartForm x) L p)) := by
  have ht := (chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source E x))
  filter_upwards [H.small.eventually H.family.velocity,H.small.eventually H.family.speed,
    H.small.eventually (H.family.inside ht)] with p hv he hm
  apply length_constant
  intro t ht'
  have hd := (hv t (Set.Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  rw [lift_speed hd.differentiableAt (hm (Set.Ioo_subset_Icc_self ht')),hd.deriv,
    Geometry.cost,Function.comp_apply,← he (clamp t)]
  unfold line Geometry.energy momentum
  ring


lemma normal_upper [IsRiemannianManifold 𝓘(ℝ,E) X]
    (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ p in 𝓝 (chartAt E x x,chartAt E x x),
      dist ((chartAt E x).symm p.1) ((chartAt E x).symm p.2) ≤
        Real.sqrt (2 * Geometry.cost (chartForm x) L p) := by
  have ht := (chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source E x))
  filter_upwards [trajectory_length H,H.endpoints_eq,H.small.eventually H.family.paths,
    H.small.eventually H.family.regular_line,H.small.eventually (H.family.inside ht)]
      with p hl he hp hs hm
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 ((chartAt E x).symm ∘ line U (L p)) I :=
    contMDiffOn_chart_symm.comp (contMDiffOn_iff_contDiffOn.mpr hs) hm
  have h0 : line U (L p) 0 = p.1 := by
    rw [line,show clamp 0 = 0 from clamp_val 0,hp.1]
    have h := congrArg Prod.fst he
    exact h
  have h1 : line U (L p) 1 = p.2 := by
    rw [line,show clamp 1 = 1 from clamp_val 1]
    exact congrArg Prod.snd he
  have hd := riemannianEDist_le_pathELength hc
    (congrArg (chartAt E x).symm h0) (congrArg (chartAt E x).symm h1) zero_le_one
  rw [hl,← IsRiemannianManifold.out,edist_dist] at hd
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hd

end
end PolarHeat.Riemann
