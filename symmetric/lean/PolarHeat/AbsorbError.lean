/-
Convert exponential losses into any relative time order on a smaller ball.
-/
import PolarHeat.AnnulusDecay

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

omit [FiniteDimensional ℝ E] in
lemma leader_absorb {R : ℝ} {r : ℝ} (hr : r^2 < R) (b : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : E, ‖x‖ ≤ r →
      2 * exp (-R/(4*t)) ≤ t^b * leader t x := by
  filter_upwards [gaussian_gain hr 2 (-((b:ℝ) + -halfDim E)),self_mem_nhdsWithin]
    with t hh ht y hy
  change 0 < t at ht
  rw [rpow_neg ht.le,rpow_add ht,rpow_natCast] at hh
  have he : exp (-(r^2)/(4*t)) ≤ exp (-(‖y‖^2)/(4*t)) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) hy 2)) (by positivity))
  rw [leader_eq,← mul_assoc,mul_comm (t^b * _),← div_le_iff₀ (by positivity :
    0 < t^b * t^(-halfDim E))]
  exact le_trans (le_of_eq (by ring)) (hh.trans he)

theorem relative_error (h : Normalized g) (c : Truncation χ) {R : ℝ}
    (hp : 0 < R) (b : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ ball (0:E) r,
      t^(b+1) * cutoff g χ (b+1) t y + t * exp (-R/(4*t)) ≤ t^b * leader t y := by
  let r := √(R/2)
  have hr : r^2 < R := by rw [sq_sqrt (half_pos hp).le];exact half_lt_self hp
  obtain ⟨C,hC,hc⟩ := c.size h (b+1)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t*C < 1/2 :=
    (show ContinuousWithinAt (fun t : ℝ => t*C) (Set.Ioi 0) 0 from
      (continuous_id.mul continuous_const).continuousWithinAt).tendsto.eventually
        (gt_mem_nhds (by norm_num))
  refine ⟨r,sqrt_pos.mpr (half_pos hp),?_⟩
  filter_upwards [hc,hh,leader_absorb (E := E) hr b,Ioo_mem_nhdsGT one_pos]
    with t ha hb he ht y hy
  have h₁ := mul_le_mul_of_nonneg_left (ha y).2 (pow_nonneg ht.1.le (b+1))
  have h₂ := mul_le_mul_of_nonneg_right hb.le
    (mul_nonneg (pow_nonneg ht.1.le b) (leader_pos ht.1 y).le)
  have h₃ := he y (by simpa [mem_ball] using (show dist y (0:E) ≤ r from (mem_ball.mp hy).le))
  have h₄ := mul_le_of_le_one_left (exp_pos (-R/(4*t))).le ht.2.le
  rw [pow_succ] at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄]
end
end PolarHeat.Geometry
