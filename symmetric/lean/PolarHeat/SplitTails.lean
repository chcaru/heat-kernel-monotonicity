/-
Uniform exponential control of the convolution away from minimizers and of the last-step error.
-/
import PolarHeat.GaussianSlack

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

open Gradient Real
variable {a y : X} {r C R ε B A : ℝ}

theorem split_tail (hr : 0 < r) (hs : 0 < s) (hA : dist a y^2 < A)
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, A ≤ Gradient.cost r s a y z →
      C * (K (r*t) a z * K (s*t) z y) ≤ ε * K t a y := by
  obtain ⟨W,hW,hw⟩ := exists_between hA
  have h := half_pos (sub_pos.mpr hw)
  filter_upwards [k.scaled_upper hr h,k.scaled_upper hs h,k.exponential_slack hW hε C,
    self_mem_nhdsWithin] with t ht ht' he hp z hz
  change 0 < t at hp
  refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul (ht a z) (ht' z y)
    (k.nonneg (mul_pos hs hp) z y) (exp_pos _).le).trans ?_) hC) he
  rw [← exp_add,← add_div,exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold Gradient.cost at hz
  linarith

theorem split_remainder (hr : 0 < r) (hs : 0 < s) (hA : dist a y^2 < R/s)
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
      C * (K (r*t) a z * exp (-R/(4*(s*t)))) ≤ ε * K t a y := by
  obtain ⟨W,hW,hw⟩ := exists_between hA
  filter_upwards [k.scaled_upper hr (sub_pos.mpr hw),k.exponential_slack hW hε C,
    self_mem_nhdsWithin] with t ht he hp z
  change 0 < t at hp
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (ht a z) (exp_pos _).le).trans ?_) hC) he
  rw [← exp_add,exp_le_exp,show -R/(4*(s*t)) = -(R/s)/(4*t) by field_simp,← add_div]
  exact div_le_div_of_nonneg_right (by linarith [div_nonneg (sq_nonneg (dist a z)) hr.le])
    (by positivity)

end HeatKernel
end
end PolarHeat.Riemann
