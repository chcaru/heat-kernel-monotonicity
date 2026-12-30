/-
Distance comparison from the frame speed and a family of paths with the prescribed speed.
-/
import PolarHeat.AtlasSpeedLimit
import PolarHeat.MetricSpeedIntegral
import PolarHeat.NormalUpper

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]
namespace SpeedAtlas
variable (h : SpeedAtlas E X)
variable {c : ℝ → X}
open scoped ENNReal
omit [FiniteDimensional ℝ E]

lemma continuous_speed (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c) :
    letI := h.tensor
    Continuous fun t => ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1‖ := by
  letI := h.tensor
  haveI := h.continuous_tensor
  have ha : Continuous (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  let v (t : ℝ) := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1
  have hv : Continuous (fun t => (⟨c t,v t⟩ : TangentBundle 𝓘(ℝ,E) X)) :=
    (hc.continuous_tangentMap le_rfl).comp ha
  have ht := Continuous.inner_bundle (E := TangentSpace 𝓘(ℝ,E) (M := X)) (F := E)
    (b := c) (v := v) (w := v) hv hv
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    using ht.sqrt

lemma lower (x y : X) : letI := h.tensor
    edist x y ≤ riemannianEDist 𝓘(ℝ,E) x y := by
  letI := h.tensor
  by_contra! he
  obtain ⟨γ,hx,hy,hg,hl,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt he zero_lt_one
  rw [pathELength_eq_lintegral_mfderiv_Ioo] at hl
  have hu := distance_bound hg.continuous (h.continuous_speed hg) (fun _ => norm_nonneg _)
    (fun t => h.speed_limit ((hg t).mdifferentiableAt one_ne_zero))
  rw [hx,hy] at hu
  exact hl.not_ge (by simpa only [ofReal_norm] using hu)

lemma upper {x y : X} (hx : c 0 = x) (hy : c 1 = y)
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, Tendsto (fun u => dist (c t) (c (t+u))^2 / u^2)
      (𝓝[≠] 0) (𝓝 (dist x y ^ 2))) : letI := h.tensor
    riemannianEDist 𝓘(ℝ,E) x y ≤ edist x y := by
  letI := h.tensor
  refine (riemannianEDist_le_pathELength hc hx hy zero_le_one).trans ?_
  have hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1‖^2 = dist x y^2 :=
    fun t ht => tendsto_nhds_unique (h.speed_limit ((hc.contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)) (hd t ht)
  rw [length_constant hb,Real.sqrt_sq dist_nonneg,edist_dist]
end SpeedAtlas
end
end PolarHeat.Riemann
