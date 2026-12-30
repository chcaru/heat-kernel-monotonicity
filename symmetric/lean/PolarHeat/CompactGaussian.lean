/-
Sharp local lower estimate and global exponential upper estimate on every compact Riemannian manifold.
-/
import PolarHeat.CompactPatchEstimate
import PolarHeat.GaussianDoubling
import PolarHeat.ShortLower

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

open Metric Real

theorem sharp : ∃ c > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p,
    Sharp K (halfDim E) c t p := by
  refine compact_bound (fun _ _ _ hl _ _ h => h.shrink hl) ?_
  intro x
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E := E) x
  obtain ⟨χ,S,b⟩ := h.patch
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (b.domain.mem_nhds b.center)
  obtain ⟨c,hc,hg⟩ := b.compact_patch k (isCompact_closedBall _ _) hsub
  have hx := mem_chart_source E x
  refine ⟨(chartAt E x).source ∩ (chartAt E x) ⁻¹' closedBall (chartAt E x x) δ,
    inter_mem ((chartAt E x).open_source.mem_nhds hx)
      ((chartAt E x).continuousAt hx |>.preimage_mem_nhds (closedBall_mem_nhds _ hδ)),
    c,hc,?_⟩
  filter_upwards [hg] with t ht p hp
  have hh := ht (chartAt E x p) hp.2
  rwa [b.base _ (hsub hp.2),(chartAt E x).left_inv hp.1] at hh

theorem global_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, |K t x y| ≤ exp ((ε - dist x y ^ 2) / (4*t)) := by
  obtain ⟨c,hc,he⟩ := k.sharp
  refine Capped.global (R := c) ?_ hc k hε
  apply capped_of_pow (C := 1/c) (d := -halfDim E)
  filter_upwards [he] with t ht x y
  rw [mul_assoc,one_div,← div_eq_inv_mul,le_div_iff₀' hc]
  exact ((ht y).2 x).1

theorem short_lower : ∃ r > 0, Bridge.LowerRange K (fun t => t^halfDim E) r := by
  obtain ⟨c,hc,he⟩ := k.sharp
  refine ⟨c,hc,c,hc,?_⟩
  filter_upwards [he] with t ht x y hxy
  have hp := (ht y).1
  have hh := ((ht y).2 x).2 hxy
  have hpos : 0 < Bridge.scale (fun t => t^halfDim E) (Bridge.energy x y) t := by
    unfold Bridge.scale;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hpos.le)
  rw [Bridge.scale,Bridge.energy,comparisonWeight,show dist x y ^ 2 / 2 / (2*t) =
    dist x y ^ 2 / (4*t) by ring,neg_div,exp_neg,rpow_neg hp.le]
  exact le_of_eq (by field_simp)

end HeatKernel
end
end PolarHeat.Riemann
