/-
The full equally spaced mesh bound for j < k. Both constants depend only on the two derivative orders.
-/
import PolarHeat.StencilTaylor

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Finset
namespace Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n j : ℕ} {h C B : ℝ}

def factor (j : Fin (n+1)) := (j.val.factorial:ℝ) * ∑ i : Fin (n+1),‖row j i‖

theorem bound (j : Fin (n+1)) (hp : 0 < h)
    (hf : ∀ x ∈ Set.Icc 0 (span n h),ContDiffAt ℝ ((n:ℕ∞ω)+1) f x)
    (hb : ∀ x ∈ Set.Icc 0 (span n h),‖f x‖ ≤ B)
    (hc : ∀ x ∈ Set.Icc 0 (span n h),‖iteratedDeriv (n+1) f x‖ ≤ C)
    (hC : 0 ≤ C) :
    h^j.val * ‖iteratedDeriv j.val f 0‖ ≤ factor j * (B+C*(span n h)^(n+1)) := by
  have hs := span_pos n hp
  have hm : (0:ℝ) ∈ Set.Icc 0 (span n h) := ⟨le_rfl,hs.le⟩
  have hu := recover f (Set.Icc 0 (span n h)) j h
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs)
    ((hf _ hm).of_le (by exact_mod_cast j.isLt.le)) hm] at hu
  have hj : 0 < (j.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [factor,mul_assoc,← div_le_iff₀' hj,← inv_mul_eq_div,← mul_assoc,
    ← Real.norm_of_nonneg (show 0 ≤ (j.val.factorial:ℝ)⁻¹*h^j.val by positivity),← norm_smul,← hu,
    sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (taylor_bound i hp hf hb hc hC) (norm_nonneg _)
end Stencil
end
end PolarHeat.Geometry
