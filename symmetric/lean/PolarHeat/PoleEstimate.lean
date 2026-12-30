/-
A relative pole derivative estimate for the classical heat kernel, with an exponentially small tail.
-/
import PolarHeat.PoleValueBound
import PolarHeat.FirstVariationEstimate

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

include k b

variable {M : E → ℝ} (hn : 2 * ((1:ℕ):ℝ) < -halfDim E + n)
  (hm : ∀ a ∈ S, 0 < M a ∧ Trial E (trial G F r χ n a)
      (force G F r χ n a) ∧
      Initial μ K (trial G F r χ n a) (fun t y => K t y (F a 0) * M a))
include hn hm

open Real
set_option maxHeartbeats 500000 in
theorem estimate (ha : a ∈ S) (v : E) (hl : 2 ≤ n) :
    ∃ C ≥ (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      |(fderiv ℝ (k.sectionAt t ∘ (chartAt E x).symm) a v) y +
        phaseRate x Z d a v y * K t y (F a 0) / t| ≤
      C * (K t y (F a 0) + exp (-R/(4*t))) := by
  obtain ⟨B,hB,hL⟩ := b.rate_bound ha v
  obtain ⟨C,hC,P,hP,h⟩ := b.remainder_bound ha v n
  obtain ⟨Q,hQ,hq⟩ := b.value_bound k hm ha hl
  obtain ⟨W,hW,hw⟩ := b.derivative_bound k hn hm ha v hl
  have hM := (hm a ha).1
  let R := min P (min Q W)
  refine ⟨Gradient.constant (M a) (fderiv ℝ M a v) C B,
    by unfold Gradient.constant;positivity,R,lt_min hP (lt_min hQ hW),?_⟩
  filter_upwards [h,hq,hw,Ioo_mem_nhdsGT (half_pos one_pos)] with t h₁ h₂ h₃ ht y
  have hp := ht.1
  have hh {r : ℝ} (hr : R ≤ r) : exp (-r/(4*t)) ≤ exp (-R/(4*t)) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr) (by positivity))
  exact Gradient.uniform hp ht.2.le (exp_pos _).le (h₂ y).1 hM hC (hL y)
    (k.nonneg hp _ _)
    ((h₂ y).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hh ((min_le_right _ _).trans (min_le_left _ _))) hp.le)))
    ((h₃ y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hh ((min_le_right _ _).trans (min_le_right _ _))) hp.le)))
    ((h₁ y).trans (add_le_add le_rfl (hh (min_le_left _ _))))
end Moving.Patch
end
end PolarHeat.Riemann
