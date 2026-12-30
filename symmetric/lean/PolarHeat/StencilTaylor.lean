/-
An explicit remainder bound on the interval swept out by the stencil.
-/
import PolarHeat.DerivativeStencil
import Mathlib.Tactic.Positivity

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Finset
namespace Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n j : ℕ} {h C B : ℝ}

def span (n : ℕ) (h : ℝ) := ((n:ℝ)+1)*h

lemma span_pos (n : ℕ) (hp : 0 < h) : 0 < span n h := by unfold span;positivity

lemma inside (i : Fin (n+1)) (hp : 0 < h) : (i.val:ℝ)*h ∈ Set.Icc 0 (span n h) := by
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hp.le⟩

theorem taylor_bound (i : Fin (n+1)) (hp : 0 < h)
    (hf : ∀ x ∈ Set.Icc 0 (span n h),ContDiffAt ℝ ((n:ℕ∞ω)+1) f x)
    (hb : ∀ x ∈ Set.Icc 0 (span n h),‖f x‖ ≤ B)
    (hc : ∀ x ∈ Set.Icc 0 (span n h),‖iteratedDeriv (n+1) f x‖ ≤ C)
    (hC : 0 ≤ C) :
    ‖taylorWithinEval f n (Set.Icc 0 (span n h)) 0 (i.val*h)‖ ≤ B+C*(span n h)^(n+1) := by
  have hi := inside i hp
  have hs := span_pos n hp
  have he := taylor_mean_remainder_bound (f := f) (C := C) (n := n) hs.le
    (fun y hy => (hf y hy).contDiffWithinAt) hi (by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs)
        (by simpa only [Nat.cast_succ] using hf y hy) hy]
      exact hc y hy)
  rw [sub_zero,norm_sub_rev] at he
  have hl : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine (norm_le_norm_add_norm_sub' _ (f (i.val*h))).trans (add_le_add (hb _ hi) ?_)
  exact he.trans ((div_le_self (by positivity) hl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.1 hi.2 _) hC))
end Stencil
end
end PolarHeat.Geometry
