/-
Preservation of the tensor gives equality of path lengths and contraction of distances.
-/
import PolarHeat.PreservedTangent
import PolarHeat.IntrinsicPathMetric
import PolarHeat.IntrinsicJoining

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) X]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  [IsRiemannianManifold 𝓘(ℝ,E) Y] {p : Y → X}

open Set Metric

/-- A local isometry expressed through the differential. -/
structure TangentIsometry (p : Y → X) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p
  speed : ∀ y, ∀ v : TangentSpace 𝓘(ℝ,E) y, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v‖ = ‖v‖

namespace TangentIsometry

variable {E} (e : TangentIsometry E p)
include e

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsRiemannianManifold 𝓘(ℝ,E) Y] in
theorem length {γ : ℝ → Y} (hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Icc 0 1)) :
    pathELength 𝓘(ℝ,E) (p ∘ γ) 0 1 = pathELength 𝓘(ℝ,E) γ 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [mfderiv_comp t ((e.smooth _).mdifferentiableAt (by simp))
    ((hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp))]
  simpa only [ofReal_norm] using! congrArg ENNReal.ofReal
    (e.speed (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1))

theorem short (a b : Y) : dist (p a) (p b) ≤ dist a b := by
  by_contra! ht
  have hl : riemannianEDist 𝓘(ℝ,E) a b < edist (p a) (p b) := by
    rw [← IsRiemannianManifold.out,edist_dist,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt ht)).mpr ht
  obtain ⟨γ,ha,hb,hc,hs⟩ := exists_lt_of_riemannianEDist_lt hl
  have hh := (e.smooth.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp_contMDiffOn hc
  apply hs.not_ge
  rw [IsRiemannianManifold.out («I» := 𝓘(ℝ,E)),← e.length hc]
  exact riemannianEDist_le_pathELength hh (congrArg p ha) (congrArg p hb) zero_le_one
end TangentIsometry
end
end PolarHeat.Riemann
