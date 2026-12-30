/-
After the phase derivative cancels, bound the remaining variation uniformly on the core.
-/
import PolarHeat.PoleDefectControl
import PolarHeat.UniformCenter

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

open Real
theorem core_bound (ha : a ∈ S) (v : E) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ tsupport χ,
      |remainder Z x (trial G F r χ n) a v t (F a u)| ≤
        C * Geometry.cutoff (G a) χ n t u + exp (-R/(4*t)) := by
  obtain ⟨ρ,hρ,hl⟩ := Family.lower b.moving.tensor b.moving.normal b.cutoff
    (isCompact_singleton (x := a)) n
  have hh := b.core_regular ha (rate_smooth
    (main_smooth b.moving.log b.moving.tensor b.moving.normal b.cutoff.smooth n) v)
  obtain ⟨C,hC,hA⟩ := amplitude_bound b.cutoff b.core_support hh
  obtain ⟨_,_,hp⟩ := b.cutoff.size (b.moving.normal a) n
  refine ⟨2*C,by positivity,ρ^2/2,by positivity,?_⟩
  filter_upwards [hl,hp,gaussian_gain (half_lt_self (sq_pos_of_pos hρ)) C (-halfDim E),
    Ioo_mem_nhdsGT one_pos] with t ht hpos hfar h₁ u hu
  have h₂ := h₁.1
  rw [b.remainder_value ha (b.core_support hu),abs_mul,abs_of_pos (leader_pos h₂ _)]
  refine (mul_le_mul_of_nonneg_left (hA t h₁ u hu) (leader_pos h₂ u).le).trans ?_
  rcases le_total ‖u‖ ρ with hi | hi
  · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right (ht a (Set.mem_singleton _) u hi) hC]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hpos u).1) ?_
  rw [leader_eq]
  refine le_trans ?_ hfar
  rw [mul_comm _ C,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (pow_le_pow_left₀ hρ.le hi 2)) (by positivity))) (by positivity)
end Patch
end Moving
end
end PolarHeat.Riemann
