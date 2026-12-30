/-
Convert every fixed excess in squared distance into an arbitrarily small relative heat-kernel error.
-/
import PolarHeat.CompactLower
import PolarHeat.SplitNeighborhood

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

theorem exponential_slack (h : dist a y ^ 2 < R) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C * exp (-R/(4*t)) ≤ ε * K t a y := by
  obtain ⟨A,hA,hk⟩ := k.global_lower
  filter_upwards [hk,gaussian_gain h (C/(ε*A)) 0,Ioo_mem_nhdsGT one_pos] with t ht hc hp
  have h₁ := hp.1
  have h₂ : t ^ halfDim E ≤ 1 := rpow_le_one h₁.le hp.2.le (by unfold halfDim;positivity)
  have hi := ht a y
  rw [Bridge.scale,Bridge.energy,show dist a y^2/2/(2*t) = dist a y^2/(4*t) by ring,
    mul_right_comm,← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,← neg_div] at hi
  rw [rpow_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀' (by positivity : 0 < ε*A)] at hc
  exact hc.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi.trans
      (mul_le_of_le_one_left (k.nonneg h₁ _ _) h₂)) hε.le)

omit k [FiniteDimensional ℝ E] in
lemma scaled_time (hr : 0 < r) :
    Tendsto (fun t => r*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.const_mul r)
  filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr ht

theorem scaled_upper (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, K (r*t) x y ≤
      exp ((ε - dist x y^2/r)/(4*t)) := by
  filter_upwards [(scaled_time hr).eventually (k.global_upper (r*ε) (mul_pos hr hε)),
    self_mem_nhdsWithin] with t ht hp x y
  change 0 < t at hp
  refine (le_abs_self _).trans ((ht x y).trans_eq ?_)
  congr 1
  field_simp
end HeatKernel
end
end PolarHeat.Riemann
