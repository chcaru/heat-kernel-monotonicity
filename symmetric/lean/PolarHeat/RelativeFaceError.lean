/-
The difference and its full first derivative are O(t²) relative to the positive scaled heat value.
-/
import PolarHeat.PositiveExpansion

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def RelativeError (f g : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in atStart (0:ℝ),
    ContDiffAt ℝ 1 (fun s => f z.1 s - g z.1 s) z.2 ∧
    |f z.1 z.2 - g z.1 z.2| ≤ C * z.1^2 * f z.1 z.2 ∧
    |deriv (fun s => f z.1 s - g z.1 s) z.2| ≤ C * z.1^2 * f z.1 z.2

theorem Expansion.relative (h : Expansion f p b) (k : Expansion g p b) (hp : 0 < p 0) :
    RelativeError f g := by
  obtain ⟨-,-,C,hC,he⟩ := h.difference k
  refine ⟨C / (p 0 / 2),by positivity,?_⟩
  filter_upwards [he,h.lower hp] with z hz hl
  have hb : C*z.1^2 ≤ C / (p 0 / 2) * z.1^2 * f z.1 z.2 := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((div_mul_cancel₀ C (half_pos hp).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hl.le (by positivity))) (sq_nonneg _)
  simp only [deriv_const,mul_zero,sub_zero] at hz
  exact ⟨hz.1,hz.2.1.trans hb,hz.2.2.trans hb⟩

end
end PolarHeat.Stratum
