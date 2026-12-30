/-
Absorb the additive exponential error on any strictly shorter closed range.
-/
import PolarHeat.AbsorbError

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

variable {U : Set E} {A B F : ℝ → E → ℝ} {j : ℕ} {Z : E → E}

open Riemann

theorem relative_range (h : Normalized g) (c : Truncation χ) {R r : ℝ}
    (hr : r^2 < R) (b : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y : E, ‖y‖ ≤ r →
      t^(b+1) * cutoff g χ (b+1) t y + t * exp (-R/(4*t)) ≤ t^b * leader t y := by
  obtain ⟨C,hC,hc⟩ := c.size h (b+1)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t*C < 1/2 :=
    (show ContinuousWithinAt (fun t : ℝ => t*C) (Set.Ioi 0) 0 from
      (continuous_id.mul continuous_const).continuousWithinAt).tendsto.eventually
        (gt_mem_nhds (by norm_num))
  filter_upwards [hc,hh,leader_absorb (E := E) hr b,Ioo_mem_nhdsGT one_pos]
    with t ha hb he ht y hy
  have h₁ := mul_le_mul_of_nonneg_left (ha y).2 (pow_nonneg ht.1.le (b+1))
  have h₂ := mul_le_mul_of_nonneg_right hb.le
    (mul_nonneg (pow_nonneg ht.1.le b) (leader_pos ht.1 y).le)
  have h₃ := he y hy
  have h₄ := mul_le_of_le_one_left (exp_pos (-R/(4*t))).le ht.2.le
  rw [pow_succ] at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄]
end
end PolarHeat.Geometry
