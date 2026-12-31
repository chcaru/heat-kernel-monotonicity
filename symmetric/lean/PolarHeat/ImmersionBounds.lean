/-
A differential isometry into a possibly higher-dimensional manifold preserves path lengths and is distance nonincreasing.
-/
import PolarHeat.LiftPathLength

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

open Set

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y] {f : Y → X}
    (h : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (s : ∀ y, ∀ v : TangentSpace 𝓘(ℝ,F) y, ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y v‖ = ‖v‖)
include h s

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsRiemannianManifold 𝓘(ℝ,F) Y] in
theorem path_length {γ : ℝ → Y} (hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) 1 γ (Icc 0 1)) :
    pathELength 𝓘(ℝ,E) (f ∘ γ) 0 1 = pathELength 𝓘(ℝ,F) γ 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [mfderiv_comp t ((h _).mdifferentiableAt (by simp))
    ((hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp))]
  simpa only [ofReal_norm] using! congrArg ENNReal.ofReal
    (s (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) γ t 1))

theorem immersion_short (a b : Y) : dist (f a) (f b) ≤ dist a b := by
  by_contra! ht
  have hl : riemannianEDist 𝓘(ℝ,F) a b < edist (f a) (f b) := by
    rw [← IsRiemannianManifold.out,edist_dist,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt ht)).mpr ht
  obtain ⟨γ,ha,hb,hc,hs⟩ := exists_lt_of_riemannianEDist_lt hl
  have hh := (h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp_contMDiffOn hc
  apply hs.not_ge
  rw [IsRiemannianManifold.out («I» := 𝓘(ℝ,E)),← path_length h s hc]
  exact riemannianEDist_le_pathELength hh (congrArg f ha) (congrArg f hb) zero_le_one

end ProductMetric

end
end PolarHeat.Riemann
