/-
A one-step interpolation bound in operator norm, obtained by sampling all directions.
-/
import PolarHeat.LineStencil

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Finset
namespace Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p v : E} {s : ℝ} {n j : ℕ} {h C B : ℝ}

theorem slope_bound (hn : 1 ≤ n) (hp : 0 < h)
    (hf : ∀ y ∈ closedBall p (span n h),ContDiffAt ℝ ∞ f y)
    (hb : ∀ y ∈ closedBall p (span n h),‖f y‖ ≤ B)
    (hc : ∀ y ∈ closedBall p (span n h),‖iteratedFDeriv ℝ (n+1) f y‖ ≤ C)
    (hC : 0 ≤ C) :
    h * ‖fderiv ℝ f p‖ ≤ factor (⟨1,by omega⟩ : Fin (n+1)) * (B+C*(span n h)^(n+1)) := by
  have hs := span_pos n hp
  have h₀ := mem_closedBall_self (x := p) hs.le
  have hB := (norm_nonneg _).trans (hb p h₀)
  rw [← le_div_iff₀' hp]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg
    (mul_nonneg (factor_nonneg _) (by positivity)) hp.le)
  intro v hv
  have hm (u) (hu : u ∈ Set.Icc 0 (span n h)) : p+u • v ∈ closedBall p (span n h) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
      Real.norm_of_nonneg hu.1]
    exact hu.2
  have he := line_bound (v := v) (⟨1,by omega⟩ : Fin (n+1)) hp hv
    (fun u hu => hf _ (hm u hu)) (fun u hu => hb _ (hm u hu))
    (fun u hu => hc _ (hm u hu)) hC
  rw [le_div_iff₀' hp]
  simpa only [pow_one,iteratedFDeriv_one_apply] using he
end Stencil
end
end PolarHeat.Geometry
