/-
On the unit interval the standard extended path length is the
integral of the ordinary Frobenius speed. In particular it is finite
for every C¹ competitor in the Riemannian distance.
-/
import MetricHeat.Coordinates
import MetricHeat.Closed
import MatrixHeat.Lengths

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold Set MeasureTheory Real
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

theorem Axes.ambientPath (h : Axes B) (γ : ℝ → SU n) :
    letI := h.atlasData
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) 1 γ (Icc 0 1) →
    ContDiffOn ℝ 1 (fun s => (γ s).val) (Icc 0 1) := by
  letI := h.atlasData
  intro hc
  exact contMDiffOn_iff_contDiffOn.mp ((h.inclusion.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    ).comp_contMDiffOn hc)

theorem Axes.path_eq (h : Axes B) (γ : ℝ → SU n) :
    letI := h.atlasData
    letI := h.bundle
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) 1 γ (Icc 0 1) →
    pathELength 𝓘(ℝ,Params d) γ 0 1 =
      ENNReal.ofReal (∫ s in (0:ℝ)..1, curveSpeed (fun r => (γ r).val) s) := by
  letI := h.atlasData
  letI := h.bundle
  intro hc
  have hi : IntegrableOn _ (Icc (0:ℝ) 1) volume := (closedSpeed (h.ambientPath γ hc)).integrableOn_Icc
  rw [pathELength_eq_lintegral_mfderiv_Ioo,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,ofReal_integral_eq_lintegral_ofReal
      (hi.mono_set Ioo_subset_Icc_self) (Eventually.of_forall fun _ => sqrt_nonneg _)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hm := Icc_mem_nhds hs.1 hs.2
  have hd := (hc s (Ioo_subset_Icc_self hs)).contMDiffAt hm
  dsimp only
  rw [h.enorm_deriv _ _ (hd.mdifferentiableAt one_ne_zero),curveSpeed,
    derivWithin_of_mem_nhds hm]

theorem Axes.distance_le (h : Axes B) (a b : SU n) :
    letI := h.atlasData
    letI := h.bundle
    ENNReal.ofReal (MatrixHeat.distance a b) ≤ riemannianEDist 𝓘(ℝ,Params d) a b := by
  letI := h.atlasData
  letI := h.bundle
  by_contra! ht
  obtain ⟨γ,h0,h1,hc,hl⟩ := exists_lt_of_riemannianEDist_lt ht
  rw [h.path_eq γ hc] at hl
  refine hl.not_ge (ENNReal.ofReal_le_ofReal (csInf_le ?_ ?_))
  · refine ⟨0,?_⟩
    rintro L ⟨f,hf,_,_⟩
    exact hf.nonneg
  exact ⟨_,closedLength (fun s _ => (γ s).property) (h.ambientPath γ hc),
    congrArg Subtype.val h0,congrArg Subtype.val h1⟩

end
end HeatKernel.FirstFoot.MetricHeat
