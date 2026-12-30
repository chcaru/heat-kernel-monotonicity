/-
The derivative estimate for a function into any real normed space, with no dimension-dependent constants.
-/
import PolarHeat.LineDerivatives

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Finset
namespace Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p v : E} {s : ℝ} {n j : ℕ} {h C B : ℝ}

theorem line_bound (i : Fin (n+1)) (hp : 0 < h) (hv : ‖v‖ = 1)
    (hf : ∀ x ∈ Set.Icc 0 (span n h),ContDiffAt ℝ ∞ f (p+x • v))
    (hb : ∀ x ∈ Set.Icc 0 (span n h),‖f (p+x • v)‖ ≤ B)
    (hc : ∀ x ∈ Set.Icc 0 (span n h),‖iteratedFDeriv ℝ (n+1) f (p+x • v)‖ ≤ C)
    (hC : 0 ≤ C) :
    h^i.val * ‖iteratedFDeriv ℝ i.val f p (fun _ => v)‖ ≤
      factor i * (B+C*(span n h)^(n+1)) := by
  have hi (k : ℕ) (x) (hx : x ∈ Set.Icc 0 (span n h)) :=
    (hf x hx).of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hh : (0:ℝ) ∈ Set.Icc 0 (span n h) := ⟨le_rfl,(span_pos n hp).le⟩
  have hd : ∀ x ∈ Set.Icc 0 (span n h),
      ‖iteratedDeriv (n+1) (fun u : ℝ => f (p+u • v)) x‖ ≤ C := by
    intro x hx
    rw [on_line (hi _ x hx)]
    apply le_trans (ContinuousMultilinearMap.le_opNorm ..)
    simpa [hv] using hc x hx
  have he := bound (f := fun u : ℝ => f (p+u • v)) i hp (fun x hx =>
    ((hf x hx).comp x (by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ => p + u • v) x)).of_le
      (by exact_mod_cast WithTop.coe_le_coe.mpr (le_top (a := (n:ℕ∞)+1)))) hb hd hC
  rwa [on_line (hi _ _ hh),zero_smul,add_zero] at he

theorem factor_nonneg (i : Fin (n+1)) : 0 ≤ factor i := by
  unfold factor
  positivity
end Stencil
end
end PolarHeat.Geometry
