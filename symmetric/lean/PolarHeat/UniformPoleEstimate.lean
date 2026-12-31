/-
At one pole the Gaussian comparison uses a single positive normalization for all times and all observation points.
-/
import PolarHeat.SpatialEnlargement
import PolarHeat.CentralTrial
import PolarHeat.GaussianPowers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace Moving.Patch

variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}
    (b : Moving.Patch x G F Z r d χ S)

open Real

local notation "o" => chartAt E x x
include b

include k
set_option maxHeartbeats 650000 in
theorem pole_estimate :
    ∃ m > 0, ∃ C > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y,
      |K t y x * m - comparisonWeight (halfDim E) t (dist y x ^ 2)| ≤
        C*(t+dist y x ^ 2)*comparisonWeight (halfDim E) t (dist y x ^ 2) + t*t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E)
  obtain ⟨M,hM⟩ := b.mass k hn
  have hg := hM o b.center
  have hP : IsCompact ({o} : Set E) := isCompact_singleton
  have hS : ({o} : Set E) ⊆ S := Set.singleton_subset_iff.mpr b.center
  obtain ⟨B,hB,hb⟩ := b.size hP hS (n+1)
  obtain ⟨R,hR,he⟩ := b.dominates hP hS n
  obtain ⟨a,ha,ρ,hρ,hc⟩ := b.trial_near (n+1)
  refine ⟨M o,hg.1,a+(B+1)/ρ^2+B,by positivity,?_⟩
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hb.and he)
  filter_upwards [hb,hc,Ioo_mem_nhdsGT (lt_min hδ (show (0:ℝ) < 1/8 by norm_num)),
    (gaussian_power hR (-1)).eventually (gt_mem_nhds one_pos)] with t h₁ h₂ ht hp y
  obtain ⟨htδ,ht'⟩ := lt_min_iff.mp ht.2
  have hu (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :=
    hd (show s ∈ Set.Ioo (0:ℝ) δ from ⟨hs.1,hs.2.trans htδ⟩)
  have ho : o ∈ ({o} : Set E) := Set.mem_singleton _
  have hu' := h₁ _ ho y
  rw [b.origin_eq,mul_assoc] at hu'
  have hh := hg.2.1.compare_at k hg.2.2 hR ht.1 (by linarith)
    (fun s hs y => ((hu s hs).1 o ho y).1) (fun s hs => (hu s hs).2 o ho) y
  rw [b.origin_eq] at hh
  have hw : 0 ≤ comparisonWeight (halfDim E) t (dist y x ^ 2) := by
    have := ht.1
    unfold comparisonWeight
    positivity
  refine Comparison.combine ht.1 (by linarith) hw hB hu'.1 hu'.2
    (Comparison.enlarge ht.1 hw hB ha.le hρ hu'.1 hu'.2 (h₂ y)) hh ?_
  change t^(-1:ℝ) * _ < 1 at hp
  rw [rpow_neg_one,inv_mul_lt_iff₀ ht.1,mul_one] at hp
  exact hp.le

end Moving.Patch

end
end PolarHeat.Riemann
